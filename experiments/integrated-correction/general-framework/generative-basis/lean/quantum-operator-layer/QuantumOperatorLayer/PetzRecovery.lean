import QuantumOperatorLayer.QuantumOperatorBase
import ObservationalChannels.ObservationalFidelity
import ProbabilityCore.ClassicalRecovery
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Quantitative Petz Recovery, Barnum–Knill Bound, Quantum χ²₁-Divergence, & Classical Bayes–Petz (`PetzRecovery`)

`Worker M3b`, 26 November 2026. Formalizes Capability 4 (`Props 4A, 4B, 4C, 4D` of
`PAPER-ATTACK.md`) in `QuantumOperatorLayer` under Lean `v4.30.0-rc2` strictly against the
verified prebuilt Mathlib `.olean` whitelist:

1. **Prop 4A (Explicit Kraus Petz Transpose Map):** `petzChannel`, `petz_is_cptp`,
   `petz_fixes_reference`, `petz_unitary_exact_recovery`, Type I block-diagonal conditional
   expectation `petz_condExp_exact_recovery` (retaining `σ ∈ A`), and explicit amplitude-damping
   irreversibility witness `petz_ampDamp_nonrecovery_witness` (`γ = 1/2`, `traceDist = 1/3 > 0`).
2. **Prop 4B (Barnum–Knill Near-Optimal Entanglement Fidelity):** `entanglementFidelity`,
   `barnum_knill_petz_bound` (`Fe(σ, R ∘ Φ)^2 ≤ Fe(σ, R_{σ,Φ} ∘ Φ)` via finite-sum Cauchy–Schwarz
   on the `(s_a s_{a'})^{3/4}` factorization), and `barnum_knill_strict_suboptimality_witness`
   (bit-flip `p = 1/4`: `5/8 < 3/4` while `(3/4)^2 ≤ 5/8`).
3. **Prop 4C (Trace-Norm & Quantum `χ²₁`-Divergence Schur-Complement Bounds):** `chi2Divergence`,
   `cptp_traceDist_data_processing`, `chi2_data_processing` (retaining `IsPosDef (Φ.apply σ.mat)`),
   `traceNorm_sq_le_chi2`, `four_mul_traceDist_sq_le_chi2`, and `continuous_chi2_headroom_margin`
   (continuous operator analogue of `Becoming.PacedStock.slack_certifies_fine_kernel`).
4. **Prop 4D (Classical Bayes–Petz KL + Pinsker):** `klDiv`,
   `bayesKernel`, `bayesRecover`, `classical_pinsker`, `classical_bayes_petz_recovery_bound`,
   `kl_zero_exact_reversibility` (probabilistic analogue of `OplaxHistory.chi_bijective_iff_bc_all`),
   and `kl_loss_margin_transfer` (joining directly with `ObservationalFidelity.viability_risk_transfer_bound`).
5. **Rank-Deficient Support-Projected Petz Recovery, Barnum–Knill, & `χ²₁`:** `supportProj`,
   `sqrtPos`, `pinvSqrtPos`, `pinvPos`, `SupportSub`, CPTP completion `petzSupportChannel`,
   `petzSupport_fixes_reference`, `petzSupport_unitary_exact_recovery`,
   `petzSupport_condExp_exact_recovery`, `barnum_knill_petz_support_bound`,
   `chi2SupportDivergence`, `chi2Support_data_processing`, `traceNorm_sq_le_chi2Support`,
   and `continuous_chi2Support_headroom_margin`.

Note: Naive non-commutative `0.5 * ‖ρ - R(Φ(ρ))‖₁² ≤ ΔD` (4.0a) is false (refuted on 2×2
Z-dephasing), and universal JRS rotated Petz / Umegaki DPI (4.0b) is deferred (requires Lieb/CFC).
-/

namespace QuantumOperatorLayer

open scoped Matrix BigOperators

/-! ## Section 0: Spectral Witness Commutation, Square-Root Uniqueness, & Gram Sum Identity -/

theorem IsPosDef.add {n : Type*} [Fintype n] {A B : Matrix n n ℂ}
    (hA : IsPosDef A) (hB : IsPosDef B) : IsPosDef (A + B) := by
  refine ⟨hA.1.add hB.1, fun v hv => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  exact add_pos (hA.2 v hv) (hB.2 v hv)

theorem SpectralWitness.commute_funcApply {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) {C : Matrix n n ℂ}
    (hC : C * A = A * C) (f : ℝ → ℝ) :
    C * w.funcApply f = w.funcApply f * C := by
  let C' : Matrix n n ℂ := w.Uᴴ * C * w.U
  have hD : C' * Matrix.diagonal (fun i => (w.eigs i : ℂ)) =
      Matrix.diagonal (fun i => (w.eigs i : ℂ)) * C' := by
    calc
      C' * Matrix.diagonal (fun i => (w.eigs i : ℂ))
          = w.Uᴴ * C * (w.U * Matrix.diagonal (fun i => (w.eigs i : ℂ)) * w.Uᴴ) * w.U := by
        simp only [C', Matrix.mul_assoc, w.unitary.1, Matrix.mul_one]
      _ = w.Uᴴ * (C * A) * w.U := by rw [← w.decomp]; simp only [Matrix.mul_assoc]
      _ = w.Uᴴ * (A * C) * w.U := by rw [hC]
      _ = w.Uᴴ * (w.U * Matrix.diagonal (fun i => (w.eigs i : ℂ)) * w.Uᴴ) * C * w.U := by
        rw [← w.decomp]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (w.eigs i : ℂ)) * C' := by
        simp only [C', Matrix.mul_assoc]
        rw [← Matrix.mul_assoc w.Uᴴ w.U, w.unitary.1, Matrix.one_mul]
  have hDf : C' * Matrix.diagonal (fun i => (f (w.eigs i) : ℂ)) =
      Matrix.diagonal (fun i => (f (w.eigs i) : ℂ)) * C' := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : w.eigs i = w.eigs j
    · rw [hij, mul_comm]
    · have hEntry := congrFun (congrFun hD i) j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hEntry
      have hdiff : ((w.eigs j : ℂ) - (w.eigs i : ℂ)) ≠ 0 := by
        intro hz
        apply hij
        have hre := congrArg Complex.re hz
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re, sub_eq_zero] at hre
        exact hre.symm
      have hC0 : C' i j = 0 := by
        have hmul : C' i j * ((w.eigs j : ℂ) - (w.eigs i : ℂ)) = 0 := by
          linear_combination hEntry
        exact (mul_eq_zero.mp hmul).resolve_right hdiff
      simp [hC0]
  calc
    C * w.funcApply f
        = (w.U * w.Uᴴ) * C * (w.U * Matrix.diagonal (fun i => (f (w.eigs i) : ℂ)) * w.Uᴴ) := by
      rw [w.unitary.2, Matrix.one_mul]; rfl
    _ = w.U * (C' * Matrix.diagonal (fun i => (f (w.eigs i) : ℂ))) * w.Uᴴ := by
      simp only [C', Matrix.mul_assoc]
    _ = w.U * (Matrix.diagonal (fun i => (f (w.eigs i) : ℂ)) * C') * w.Uᴴ := by rw [hDf]
    _ = (w.U * Matrix.diagonal (fun i => (f (w.eigs i) : ℂ)) * w.Uᴴ) * C * (w.U * w.Uᴴ) := by
      simp only [C', Matrix.mul_assoc]
    _ = w.funcApply f * C := by rw [w.unitary.2, Matrix.mul_one]; rfl

theorem PosSpectralWitness.sqrt_eq_of_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w₁ w₂ : PosSpectralWitness A) : w₁.sqrt = w₂.sqrt := by
  have hcommA : w₂.sqrt * A = A * w₂.sqrt := by
    calc
      w₂.sqrt * A = w₂.sqrt * (w₂.sqrt * w₂.sqrt) := by rw [w₂.sqrt_sq]
      _ = (w₂.sqrt * w₂.sqrt) * w₂.sqrt := (Matrix.mul_assoc _ _ _).symm
      _ = A * w₂.sqrt := by rw [w₂.sqrt_sq]
  have hcomm : w₂.sqrt * w₁.sqrt = w₁.sqrt * w₂.sqrt :=
    w₁.toSpectralWitness.commute_funcApply hcommA Real.sqrt
  have hmul : (w₁.sqrt - w₂.sqrt) * (w₁.sqrt + w₂.sqrt) = 0 := by
    calc
      (w₁.sqrt - w₂.sqrt) * (w₁.sqrt + w₂.sqrt)
          = w₁.sqrt * w₁.sqrt + w₁.sqrt * w₂.sqrt - w₂.sqrt * w₁.sqrt - w₂.sqrt * w₂.sqrt := by
        simp only [Matrix.sub_mul, Matrix.mul_add]; abel
      _ = A + w₁.sqrt * w₂.sqrt - w₁.sqrt * w₂.sqrt - A := by
        rw [w₁.sqrt_sq, w₂.sqrt_sq, hcomm]
      _ = 0 := by abel
  have hunit : IsUnit (w₁.sqrt + w₂.sqrt) := (w₁.sqrt_isPosDef.add w₂.sqrt_isPosDef).isUnit
  have hsub : w₁.sqrt - w₂.sqrt = 0 := hunit.mul_left_eq_zero.mp hmul
  exact sub_eq_zero.mp hsub

theorem PosSpectralWitness.invSqrt_eq_of_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w₁ w₂ : PosSpectralWitness A) : w₁.invSqrt = w₂.invSqrt := by
  have hsqrt := w₁.sqrt_eq_of_eq w₂
  calc
    w₁.invSqrt = w₁.invSqrt * (w₂.sqrt * w₂.invSqrt) := by rw [w₂.sqrt_mul_invSqrt, Matrix.mul_one]
    _ = (w₁.invSqrt * w₁.sqrt) * w₂.invSqrt := by rw [hsqrt, Matrix.mul_assoc]
    _ = w₂.invSqrt := by rw [w₁.invSqrt_mul_sqrt, Matrix.one_mul]

theorem complex_norm_sq_eq_mul_conj_re (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

theorem normSq_gram_eq {α β : Type*} [Fintype α] [Fintype β] (u : α → β → ℂ) :
    ∑ p : β, ∑ q : β, ‖∑ j : α, u j p * star (u j q)‖ ^ 2 =
      ∑ j : α, ∑ j' : α, ‖∑ p : β, u j p * star (u j' p)‖ ^ 2 := by
  have hL : (∑ p : β, ∑ q : β, ‖∑ j : α, u j p * star (u j q)‖ ^ 2) =
      (∑ p : β, ∑ q : β, ∑ j : α, ∑ j' : α,
        u j p * star (u j q) * (star (u j' p) * u j' q)).re := by
    simp only [complex_norm_sq_eq_mul_conj_re, star_sum, star_mul', star_star, ← Complex.re_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hR : (∑ j : α, ∑ j' : α, ‖∑ p : β, u j p * star (u j' p)‖ ^ 2) =
      (∑ j : α, ∑ j' : α, ∑ p : β, ∑ q : β,
        u j p * star (u j' p) * (star (u j q) * u j' q)).re := by
    simp only [complex_norm_sq_eq_mul_conj_re, star_sum, star_mul', star_star, ← Complex.re_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [hL, hR]
  congr 1
  calc
    ∑ p : β, ∑ q : β, ∑ j : α, ∑ j' : α, u j p * star (u j q) * (star (u j' p) * u j' q)
        = ∑ p : β, ∑ j : α, ∑ q : β, ∑ j' : α,
            u j p * star (u j q) * (star (u j' p) * u j' q) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset β)) (t := (Finset.univ : Finset α))]
      _ = ∑ j : α, ∑ p : β, ∑ q : β, ∑ j' : α,
            u j p * star (u j q) * (star (u j' p) * u j' q) := Finset.sum_comm
      _ = ∑ j : α, ∑ j' : α, ∑ p : β, ∑ q : β,
            u j p * star (u j' p) * (star (u j q) * u j' q) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          calc
            ∑ p : β, ∑ q : β, ∑ j' : α, u j p * star (u j q) * (star (u j' p) * u j' q)
                = ∑ p : β, ∑ j' : α, ∑ q : β, u j p * star (u j q) * (star (u j' p) * u j' q) := by
                  refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
            _ = ∑ j' : α, ∑ p : β, ∑ q : β, u j p * star (u j q) * (star (u j' p) * u j' q) :=
                  Finset.sum_comm
            _ = ∑ j' : α, ∑ p : β, ∑ q : β, u j p * star (u j' p) * (star (u j q) * u j' q) := by
                  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun p _ =>
                    Finset.sum_congr rfl fun q _ => by ring

/-! ## Section 0b: Support Projector, Pseudoinverse Functional Calculus, & `SupportSub` -/

theorem DensityState.nonempty {m : Type*} [Fintype m] [DecidableEq m] (σ : DensityState m) :
    Nonempty m := by
  by_contra h
  haveI : IsEmpty m := not_nonempty_iff.mp h
  have htr : σ.mat.trace = 0 := by simp [Matrix.trace]
  rw [σ.trace_one] at htr
  exact one_ne_zero htr

theorem eq_zero_of_mul_conjTranspose_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℂ} (hM : M * Mᴴ = 0) : M = 0 := by
  ext i j
  have hii : (M * Mᴴ) i i = 0 := by rw [hM]; rfl
  have hre : ((M * Mᴴ) i i).re = 0 := by rw [hii]; rfl
  rw [Matrix.mul_apply, Complex.re_sum] at hre
  have hsum : ∑ k : n, ‖M i k‖ ^ 2 = 0 := by
    rw [← hre]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_apply, complex_norm_sq_eq_mul_conj_re]
  have hsq : ‖M i j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp hsum j (Finset.mem_univ j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

theorem SpectralWitness.funcApply_eq_of_witnesses {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w₁ w₂ : SpectralWitness A) (f : ℝ → ℝ) :
    w₁.funcApply f = w₂.funcApply f := by
  let W : Matrix n n ℂ := w₁.Uᴴ * w₂.U
  have hD : Matrix.diagonal (fun i => (w₁.eigs i : ℂ)) * W =
      W * Matrix.diagonal (fun j => (w₂.eigs j : ℂ)) := by
    calc
      Matrix.diagonal (fun i => (w₁.eigs i : ℂ)) * W
          = (w₁.Uᴴ * w₁.U) * Matrix.diagonal (fun i => (w₁.eigs i : ℂ)) * (w₁.Uᴴ * w₂.U) := by
        rw [w₁.unitary.1, Matrix.one_mul]
      _ = w₁.Uᴴ * (w₁.U * Matrix.diagonal (fun i => (w₁.eigs i : ℂ)) * w₁.Uᴴ) * w₂.U := by
        simp only [Matrix.mul_assoc]
      _ = w₁.Uᴴ * A * w₂.U := by
        congr 1; congr 1; exact w₁.decomp.symm
      _ = w₁.Uᴴ * (w₂.U * Matrix.diagonal (fun j => (w₂.eigs j : ℂ)) * w₂.Uᴴ) * w₂.U := by
        congr 1; congr 1; exact w₂.decomp
      _ = (w₁.Uᴴ * w₂.U) * Matrix.diagonal (fun j => (w₂.eigs j : ℂ)) * (w₂.Uᴴ * w₂.U) := by
        simp only [Matrix.mul_assoc]
      _ = W * Matrix.diagonal (fun j => (w₂.eigs j : ℂ)) := by
        rw [w₂.unitary.1, Matrix.mul_one]
  have hDf : Matrix.diagonal (fun i => (f (w₁.eigs i) : ℂ)) * W =
      W * Matrix.diagonal (fun j => (f (w₂.eigs j) : ℂ)) := by
    ext i j
    have hij := congrArg (fun M : Matrix n n ℂ => M i j) hD
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases hW : W i j = 0
    · simp [hW]
    · rw [mul_comm (W i j)] at hij
      have hlam : (w₁.eigs i : ℂ) = (w₂.eigs j : ℂ) := mul_right_cancel₀ hW hij
      have hreal : w₁.eigs i = w₂.eigs j := Complex.ofReal_inj.mp hlam
      rw [hreal, mul_comm]
  calc
    w₁.funcApply f
        = w₁.U * Matrix.diagonal (fun i => (f (w₁.eigs i) : ℂ)) * w₁.Uᴴ := rfl
    _ = w₁.U * Matrix.diagonal (fun i => (f (w₁.eigs i) : ℂ)) * (w₁.Uᴴ * (w₂.U * w₂.Uᴴ)) := by
      rw [w₂.unitary.2, Matrix.mul_one]
    _ = w₁.U * ((Matrix.diagonal (fun i => (f (w₁.eigs i) : ℂ)) * W) * w₂.Uᴴ) := by
      simp only [W, Matrix.mul_assoc]
    _ = w₁.U * ((W * Matrix.diagonal (fun j => (f (w₂.eigs j) : ℂ))) * w₂.Uᴴ) := by rw [hDf]
    _ = (w₁.U * w₁.Uᴴ) * w₂.U * Matrix.diagonal (fun j => (f (w₂.eigs j) : ℂ)) * w₂.Uᴴ := by
      simp only [W, Matrix.mul_assoc]
    _ = w₂.funcApply f := by
      rw [w₁.unitary.2, Matrix.one_mul]; rfl

theorem SpectralWitness.eigs_nonneg_of_psd {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) (hA : IsPosSemidef A) (i : n) :
    0 ≤ w.eigs i := by
  let v : n → ℂ := fun r => w.U r i
  have hU : w.Uᴴ *ᵥ v = Pi.single i 1 := by
    ext j
    have hji := congrArg (fun M : Matrix n n ℂ => M j i) w.unitary.1
    simpa [v, Matrix.mulVec, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, dotProduct,
      eq_comm] using hji
  have hAv : star v ⬝ᵥ (A *ᵥ v) = (w.eigs i : ℂ) := by
    calc
      star v ⬝ᵥ (A *ᵥ v)
          = star v ⬝ᵥ ((w.U * Matrix.diagonal (fun k => (w.eigs k : ℂ)) * w.Uᴴ) *ᵥ v) := by
        congr 1; congr 1; exact w.decomp
      _ = star (w.Uᴴ *ᵥ v) ⬝ᵥ (Matrix.diagonal (fun k => (w.eigs k : ℂ)) *ᵥ (w.Uᴴ *ᵥ v)) := by
        simpa [Matrix.conjTranspose_conjTranspose] using
          quadForm_conj w.Uᴴ (Matrix.diagonal (fun k => (w.eigs k : ℂ))) v
      _ = (w.eigs i : ℂ) := by
        rw [hU]; simp [dotProduct, Matrix.mulVec_single, Pi.single_apply]
  have hq := hA.2 v
  rw [hAv] at hq
  simpa using hq

theorem SpectralWitness.funcApply_sub {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) (f g : ℝ → ℝ) :
    w.funcApply f - w.funcApply g = w.funcApply (fun x => f x - g x) := by
  simp only [SpectralWitness.funcApply, ← Matrix.mul_sub, ← Matrix.sub_mul]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- Orthogonal projection onto the positive spectral support `span{u_i | λ_i > 0}`. -/
noncomputable def SpectralWitness.supportProj {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) : Matrix n n ℂ :=
  w.funcApply (fun x => if 0 < x then 1 else 0)

noncomputable abbrev supportProj {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) : Matrix n n ℂ :=
  w.supportProj

/-- Positive-part square root `A_+^{1/2}` via `funcApply`. -/
noncomputable def SpectralWitness.sqrtPos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) : Matrix n n ℂ :=
  w.funcApply (fun x => if 0 < x then Real.sqrt x else 0)

noncomputable abbrev sqrtPos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) : Matrix n n ℂ :=
  w.sqrtPos

/-- Moore–Penrose square-root pseudoinverse `(A^+)^{1/2}` via `funcApply`. -/
noncomputable def SpectralWitness.pinvSqrtPos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) : Matrix n n ℂ :=
  w.funcApply (fun x => if 0 < x then (Real.sqrt x)⁻¹ else 0)

noncomputable abbrev pinvSqrtPos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) : Matrix n n ℂ :=
  w.pinvSqrtPos

/-- Moore–Penrose spectral pseudoinverse `A^+` via `funcApply`. -/
noncomputable def SpectralWitness.pinvPos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) : Matrix n n ℂ :=
  w.funcApply (fun x => if 0 < x then x⁻¹ else 0)

noncomputable abbrev pinvPos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) : Matrix n n ℂ :=
  w.pinvPos

/-- Basis-independent spectral pseudoinverse `A^+` of a Hermitian matrix. -/
noncomputable def pinvOfHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsHermitian A) : Matrix n n ℂ :=
  (SpectralWitness.ofHermitian hA).pinvPos

theorem supportProj_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) : IsHermitian (supportProj w) :=
  w.funcApply_isHermitian _

theorem sqrtPos_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) : IsHermitian (sqrtPos w) :=
  w.funcApply_isHermitian _

theorem pinvSqrtPos_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) : IsHermitian (pinvSqrtPos w) :=
  w.funcApply_isHermitian _

theorem pinvPos_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) : IsHermitian (pinvPos w) :=
  w.funcApply_isHermitian _

theorem supportProj_psd {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) : IsPosSemidef (supportProj w) :=
  w.funcApply_psd fun i => by split_ifs <;> norm_num

theorem sqrtPos_psd {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) : IsPosSemidef (sqrtPos w) :=
  w.funcApply_psd fun i => by split_ifs <;> positivity

theorem pinvSqrtPos_psd {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) : IsPosSemidef (pinvSqrtPos w) :=
  w.funcApply_psd fun i => by split_ifs <;> positivity

theorem pinvPos_psd {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) : IsPosSemidef (pinvPos w) :=
  w.funcApply_psd fun i => by
    split_ifs with hi
    · exact inv_nonneg.mpr (le_of_lt hi)
    · norm_num

theorem supportProj_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) :
    supportProj w * supportProj w = supportProj w := by
  rw [supportProj, SpectralWitness.supportProj, w.funcApply_mul]
  exact w.funcApply_congr fun i => by split_ifs <;> ring

theorem one_sub_supportProj_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) :
    1 - supportProj w = w.funcApply (fun x => if 0 < x then 0 else 1) := by
  rw [← w.funcApply_one, supportProj, SpectralWitness.supportProj, w.funcApply_sub]
  exact w.funcApply_congr fun i => by split_ifs <;> norm_num

theorem one_sub_supportProj_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) : IsHermitian (1 - supportProj w) :=
  isHermitian_one.sub (supportProj_isHermitian w)

theorem one_sub_supportProj_psd {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) : IsPosSemidef (1 - supportProj w) := by
  rw [one_sub_supportProj_eq]
  exact w.funcApply_psd fun i => by split_ifs <;> norm_num

theorem one_sub_supportProj_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) :
    (1 - supportProj w) * (1 - supportProj w) = 1 - supportProj w := by
  rw [one_sub_supportProj_eq, w.funcApply_mul]
  exact w.funcApply_congr fun i => by split_ifs <;> ring

theorem one_sub_supportProj_mul_supportProj {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) :
    (1 - supportProj w) * supportProj w = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, supportProj_sq, sub_self]

theorem supportProj_mul_one_sub_supportProj {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) :
    supportProj w * (1 - supportProj w) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, supportProj_sq, sub_self]

theorem sqrtPos_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) (hA : IsPosSemidef A) :
    sqrtPos w * sqrtPos w = A := by
  rw [sqrtPos, SpectralWitness.sqrtPos, w.funcApply_mul]
  have hcongr : w.funcApply (fun x => (if 0 < x then Real.sqrt x else 0) *
      (if 0 < x then Real.sqrt x else 0)) = w.funcApply id := by
    refine w.funcApply_congr fun i => ?_
    by_cases hi : 0 < w.eigs i
    · simp [hi, Real.mul_self_sqrt (le_of_lt hi)]
    · have h0 : w.eigs i = 0 := le_antisymm (not_lt.mp hi) (w.eigs_nonneg_of_psd hA i)
      simp [h0]
  rw [hcongr, w.funcApply_id]

theorem pinvSqrtPos_mul_sqrtPos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) :
    pinvSqrtPos w * sqrtPos w = supportProj w := by
  rw [pinvSqrtPos, SpectralWitness.pinvSqrtPos, sqrtPos, SpectralWitness.sqrtPos, w.funcApply_mul]
  refine w.funcApply_congr fun i => ?_
  by_cases hi : 0 < w.eigs i
  · have hne : Real.sqrt (w.eigs i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hi)
    simp [hi, inv_mul_cancel₀ hne]
  · simp [hi]

theorem sqrtPos_mul_pinvSqrtPos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) :
    sqrtPos w * pinvSqrtPos w = supportProj w := by
  rw [sqrtPos, SpectralWitness.sqrtPos, pinvSqrtPos, SpectralWitness.pinvSqrtPos, w.funcApply_mul]
  refine w.funcApply_congr fun i => ?_
  by_cases hi : 0 < w.eigs i
  · have hne : Real.sqrt (w.eigs i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hi)
    simp [hi, mul_inv_cancel₀ hne]
  · simp [hi]

theorem pinvSqrtPos_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) :
    pinvSqrtPos w * pinvSqrtPos w = pinvPos w := by
  rw [pinvSqrtPos, SpectralWitness.pinvSqrtPos, w.funcApply_mul]
  refine w.funcApply_congr fun i => ?_
  by_cases hi : 0 < w.eigs i
  · simp [hi, ← mul_inv, Real.mul_self_sqrt (le_of_lt hi)]
  · simp [hi]

theorem pinvSqrtPos_mul_self_mul_pinvSqrtPos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) (hA : IsPosSemidef A) :
    pinvSqrtPos w * A * pinvSqrtPos w = supportProj w := by
  calc
    pinvSqrtPos w * A * pinvSqrtPos w
        = pinvSqrtPos w * (sqrtPos w * sqrtPos w) * pinvSqrtPos w := by rw [sqrtPos_sq w hA]
    _ = (pinvSqrtPos w * sqrtPos w) * (sqrtPos w * pinvSqrtPos w) := by
        simp only [Matrix.mul_assoc]
    _ = supportProj w * supportProj w := by
        rw [pinvSqrtPos_mul_sqrtPos, sqrtPos_mul_pinvSqrtPos]
    _ = supportProj w := supportProj_sq w

theorem supportProj_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) (hA : IsPosSemidef A) :
    supportProj w * A = A := by
  rw [show supportProj w * A = supportProj w * w.funcApply id from
    congrArg (supportProj w * ·) w.funcApply_id.symm]
  rw [supportProj, SpectralWitness.supportProj, w.funcApply_mul]
  have hcongr : w.funcApply (fun x => (if 0 < x then 1 else 0) * id x) = w.funcApply id := by
    refine w.funcApply_congr fun i => ?_
    by_cases hi : 0 < w.eigs i
    · simp [hi]
    · have h0 : w.eigs i = 0 := le_antisymm (not_lt.mp hi) (w.eigs_nonneg_of_psd hA i)
      simp [h0]
  rw [hcongr, w.funcApply_id]

theorem self_mul_supportProj {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) (hA : IsPosSemidef A) :
    A * supportProj w = A := by
  rw [show A * supportProj w = w.funcApply id * supportProj w from
    congrArg (· * supportProj w) w.funcApply_id.symm]
  rw [supportProj, SpectralWitness.supportProj, w.funcApply_mul]
  have hcongr : w.funcApply (fun x => id x * (if 0 < x then 1 else 0)) = w.funcApply id := by
    refine w.funcApply_congr fun i => ?_
    by_cases hi : 0 < w.eigs i
    · simp [hi]
    · have h0 : w.eigs i = 0 := le_antisymm (not_lt.mp hi) (w.eigs_nonneg_of_psd hA i)
      simp [h0]
  rw [hcongr, w.funcApply_id]

theorem one_sub_supportProj_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) (hA : IsPosSemidef A) :
    (1 - supportProj w) * A = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, supportProj_mul_self w hA, sub_self]

theorem self_mul_one_sub_supportProj {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) (hA : IsPosSemidef A) :
    A * (1 - supportProj w) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, self_mul_supportProj w hA, sub_self]

theorem pinvPos_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) (hA : IsPosSemidef A) :
    pinvPos w * A = supportProj w := by
  rw [show pinvPos w * A = pinvPos w * w.funcApply id from
    congrArg (pinvPos w * ·) w.funcApply_id.symm]
  rw [pinvPos, SpectralWitness.pinvPos, w.funcApply_mul, supportProj, SpectralWitness.supportProj]
  refine w.funcApply_congr fun i => ?_
  by_cases hi : 0 < w.eigs i
  · simp [hi, inv_mul_cancel₀ (ne_of_gt hi)]
  · have h0 : w.eigs i = 0 := le_antisymm (not_lt.mp hi) (w.eigs_nonneg_of_psd hA i)
    simp [h0]

theorem self_mul_pinvPos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) (hA : IsPosSemidef A) :
    A * pinvPos w = supportProj w := by
  rw [show A * pinvPos w = w.funcApply id * pinvPos w from
    congrArg (· * pinvPos w) w.funcApply_id.symm]
  rw [pinvPos, SpectralWitness.pinvPos, w.funcApply_mul, supportProj, SpectralWitness.supportProj]
  refine w.funcApply_congr fun i => ?_
  by_cases hi : 0 < w.eigs i
  · simp [hi, mul_inv_cancel₀ (ne_of_gt hi)]
  · have h0 : w.eigs i = 0 := le_antisymm (not_lt.mp hi) (w.eigs_nonneg_of_psd hA i)
    simp [h0]

theorem pinvOfHermitian_eq_pinvPos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsHermitian A) (w : SpectralWitness A) :
    pinvOfHermitian hA = pinvPos w := by
  rw [pinvOfHermitian, pinvPos, SpectralWitness.pinvPos]
  exact SpectralWitness.funcApply_eq_of_witnesses (SpectralWitness.ofHermitian hA) w
    (fun x => if 0 < x then x⁻¹ else 0)

theorem pinvOfHermitian_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsHermitian A) :
    IsHermitian (pinvOfHermitian hA) :=
  pinvPos_isHermitian (SpectralWitness.ofHermitian hA)

theorem pinvOfHermitian_psd {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsHermitian A) :
    IsPosSemidef (pinvOfHermitian hA) :=
  pinvPos_psd (SpectralWitness.ofHermitian hA)

theorem pinvOfHermitian_eq_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsPosDef A) :
    pinvOfHermitian hA.1 = A⁻¹ := by
  have heig : ∀ i, 0 < (SpectralWitness.ofHermitian hA.1).eigs i :=
    (Matrix.IsHermitian.posDef_iff_eigenvalues_pos hA.1).mp (isPosDef_iff_mathlib.mp hA)
  let wpos : PosSpectralWitness A :=
    { SpectralWitness.ofHermitian hA.1 with pos := heig }
  rw [pinvOfHermitian, SpectralWitness.pinvPos, wpos.inv_eq_funcApply]
  exact (SpectralWitness.ofHermitian hA.1).funcApply_congr fun i => by simp [heig i]

theorem PosSpectralWitness.supportProj_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : PosSpectralWitness A) :
    supportProj w.toSpectralWitness = 1 := by
  rw [supportProj, SpectralWitness.supportProj,
    w.toSpectralWitness.funcApply_congr (g := fun _ => 1) fun i => by simp [w.pos i],
    w.toSpectralWitness.funcApply_one]

theorem PosSpectralWitness.sqrtPos_eq_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : PosSpectralWitness A) :
    sqrtPos w.toSpectralWitness = w.sqrt := by
  rw [sqrtPos, SpectralWitness.sqrtPos, PosSpectralWitness.sqrt]
  exact w.toSpectralWitness.funcApply_congr fun i => by simp [w.pos i]

theorem PosSpectralWitness.pinvSqrtPos_eq_invSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : PosSpectralWitness A) :
    pinvSqrtPos w.toSpectralWitness = w.invSqrt := by
  rw [pinvSqrtPos, SpectralWitness.pinvSqrtPos, PosSpectralWitness.invSqrt]
  exact w.toSpectralWitness.funcApply_congr fun i => by simp [w.pos i]

/-- Support domination `supp(ρ) ⊆ supp(σ)` via vanishing quadratic forms
(definitionally identical to `UmegakiDPI.SupportLe`). -/
def SupportSub {n : Type*} [Fintype n] (ρ σ : Matrix n n ℂ) : Prop :=
  ∀ v : n → ℂ, (star v ⬝ᵥ (σ *ᵥ v)).re = 0 → (star v ⬝ᵥ (ρ *ᵥ v)).re = 0

theorem supportSub_self {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : SupportSub ρ ρ :=
  fun _ h => h

theorem supportSub_of_posDef {n : Type*} [Fintype n] (ρ : Matrix n n ℂ)
    {σ : Matrix n n ℂ} (hσ : IsPosDef σ) : SupportSub ρ σ := by
  intro v hv
  by_cases hv0 : v = 0
  · subst hv0; simp
  · exact absurd hv (ne_of_gt (hσ.2 v hv0))

/-- Any `KrausChannel` preserves `SupportSub` on positive semidefinite operators. -/
theorem supportSub_kraus_apply {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) {ρ σ : Matrix m m ℂ}
    (hσ : IsPosSemidef σ) (hsupp : SupportSub ρ σ) :
    SupportSub (Φ.apply ρ) (Φ.apply σ) := by
  intro v hv
  have hquad_eq : ∀ (X : Matrix m m ℂ),
      (star v ⬝ᵥ (Φ.apply X *ᵥ v)).re =
        ∑ k : ι, (star ((Φ.kraus k)ᴴ *ᵥ v) ⬝ᵥ (X *ᵥ ((Φ.kraus k)ᴴ *ᵥ v))).re := by
    intro X
    simp only [KrausChannel.apply, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simpa [Matrix.conjTranspose_conjTranspose] using quadForm_conj (Φ.kraus k)ᴴ X v
  rw [hquad_eq σ] at hv
  have hzero : ∀ k ∈ Finset.univ,
      (star ((Φ.kraus k)ᴴ *ᵥ v) ⬝ᵥ (σ *ᵥ ((Φ.kraus k)ᴴ *ᵥ v))).re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hσ.2 ((Φ.kraus k)ᴴ *ᵥ v)).mp hv
  rw [hquad_eq ρ]
  exact Finset.sum_eq_zero fun k hk => hsupp ((Φ.kraus k)ᴴ *ᵥ v) (hzero k hk)

theorem one_sub_supportProj_mul_eq_zero_of_supportSub {n : Type*} [Fintype n] [DecidableEq n]
    {X A : Matrix n n ℂ} (hX : IsPosSemidef X) (hA : IsPosSemidef A)
    (hsupp : SupportSub X A) (w : SpectralWitness A) :
    (1 - supportProj w) * X = 0 := by
  let Q : Matrix n n ℂ := 1 - supportProj w
  have hQh : Qᴴ = Q := (one_sub_supportProj_isHermitian w).eq
  have hQA : Q * A = 0 := one_sub_supportProj_mul_self w hA
  have hQAX : ∀ u : n → ℂ, (star u ⬝ᵥ ((Q * X * Q) *ᵥ u)).re = 0 := by
    intro u
    have hqA : star (Q *ᵥ u) ⬝ᵥ (A *ᵥ (Q *ᵥ u)) = 0 := by
      rw [← quadForm_conj Q A u, hQh, hQA, Matrix.zero_mul, Matrix.zero_mulVec, dotProduct_zero]
    have hqA_re : (star (Q *ᵥ u) ⬝ᵥ (A *ᵥ (Q *ᵥ u))).re = 0 := by rw [hqA]; rfl
    have hqX := hsupp (Q *ᵥ u) hqA_re
    have hEq : star u ⬝ᵥ ((Q * X * Q) *ᵥ u) = star (Q *ᵥ u) ⬝ᵥ (X *ᵥ (Q *ᵥ u)) := by
      simpa [hQh] using quadForm_conj Q X u
    rw [hEq, hqX]
  have hQXQ_herm : IsHermitian (Q * X * Q) := by
    simpa only [hQh] using hX.1.conj_right Q
  have hQXQ_zero : Q * X * Q = 0 := hQXQ_herm.eq_zero_of_quadForm_eq_zero hQAX
  obtain ⟨L, rfl⟩ := hX.exists_gram
  have hQL_gram : (Q * L) * (Q * L)ᴴ = 0 := by
    calc
      (Q * L) * (Q * L)ᴴ = Q * (L * Lᴴ) * Qᴴ := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Q * (L * Lᴴ) * Q := by rw [hQh]
      _ = 0 := hQXQ_zero
  have hQL : Q * L = 0 := eq_zero_of_mul_conjTranspose_eq_zero hQL_gram
  calc
    Q * (L * Lᴴ) = (Q * L) * Lᴴ := (Matrix.mul_assoc Q L Lᴴ).symm
    _ = 0 := by rw [hQL, Matrix.zero_mul]

theorem mul_one_sub_supportProj_eq_zero_of_supportSub {n : Type*} [Fintype n] [DecidableEq n]
    {X A : Matrix n n ℂ} (hX : IsPosSemidef X) (hA : IsPosSemidef A)
    (hsupp : SupportSub X A) (w : SpectralWitness A) :
    X * (1 - supportProj w) = 0 := by
  have hQ : (1 - supportProj w) * X = 0 :=
    one_sub_supportProj_mul_eq_zero_of_supportSub hX hA hsupp w
  have hadj : ((1 - supportProj w) * X)ᴴ = 0 := by rw [hQ, Matrix.conjTranspose_zero]
  rwa [Matrix.conjTranspose_mul, hX.1.eq, (one_sub_supportProj_isHermitian w).eq] at hadj

theorem supportProj_mul_eq_self_of_supportSub {n : Type*} [Fintype n] [DecidableEq n]
    {X A : Matrix n n ℂ} (hX : IsPosSemidef X) (hA : IsPosSemidef A)
    (hsupp : SupportSub X A) (w : SpectralWitness A) :
    supportProj w * X = X := by
  have h := one_sub_supportProj_mul_eq_zero_of_supportSub hX hA hsupp w
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
  exact h.symm

theorem mul_supportProj_eq_self_of_supportSub {n : Type*} [Fintype n] [DecidableEq n]
    {X A : Matrix n n ℂ} (hX : IsPosSemidef X) (hA : IsPosSemidef A)
    (hsupp : SupportSub X A) (w : SpectralWitness A) :
    X * supportProj w = X := by
  have h := mul_one_sub_supportProj_eq_zero_of_supportSub hX hA hsupp w
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h
  exact h.symm

theorem supportProj_conj_eq_self_of_supportSub {n : Type*} [Fintype n] [DecidableEq n]
    {X A : Matrix n n ℂ} (hX : IsPosSemidef X) (hA : IsPosSemidef A)
    (hsupp : SupportSub X A) (w : SpectralWitness A) :
    supportProj w * X * supportProj w = X := by
  rw [supportProj_mul_eq_self_of_supportSub hX hA hsupp w,
    mul_supportProj_eq_self_of_supportSub hX hA hsupp w]

/-! ## Section 1: Proposition 4A — Explicit Kraus Petz Transpose Map -/

/-- Explicit Kraus Petz transpose recovery channel `R_k := σ^{1/2} * K_kᴴ * τ^{-1/2}`. -/
noncomputable def petzChannel {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) {σmat : Matrix m m ℂ}
    (σw : PosSpectralWitness σmat) (τw : PosSpectralWitness (Φ.apply σmat)) :
    KrausChannel ι n m where
  kraus k := σw.sqrt * (Φ.K k)ᴴ * τw.invSqrt
  tp := by
    have hσh : σw.sqrtᴴ = σw.sqrt := σw.sqrt_isPosDef.1.eq
    have hτh : τw.invSqrtᴴ = τw.invSqrt := τw.invSqrt_isPosDef.1.eq
    calc
      ∑ k : ι, (σw.sqrt * (Φ.K k)ᴴ * τw.invSqrt)ᴴ * (σw.sqrt * (Φ.K k)ᴴ * τw.invSqrt)
          = ∑ k : ι, τw.invSqrt * (Φ.K k * (σw.sqrt * σw.sqrt) * (Φ.K k)ᴴ) * τw.invSqrt := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hσh, hτh,
          Matrix.mul_assoc]
      _ = τw.invSqrt * (∑ k : ι, Φ.K k * σmat * (Φ.K k)ᴴ) * τw.invSqrt := by
        simp only [σw.sqrt_sq, Matrix.mul_sum, Matrix.sum_mul]
      _ = τw.invSqrt * Φ.apply σmat * τw.invSqrt := rfl
      _ = 1 := τw.invSqrt_mul_self_mul_invSqrt

theorem petzChannel_apply {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) {σmat : Matrix m m ℂ}
    (σw : PosSpectralWitness σmat) (τw : PosSpectralWitness (Φ.apply σmat))
    (Y : Matrix n n ℂ) :
    (petzChannel Φ σw τw).apply Y = σw.sqrt * Φ.adjoint (τw.invSqrt * Y * τw.invSqrt) * σw.sqrt := by
  have hσh : σw.sqrtᴴ = σw.sqrt := σw.sqrt_isPosDef.1.eq
  have hτh : τw.invSqrtᴴ = τw.invSqrt := τw.invSqrt_isPosDef.1.eq
  simp only [KrausChannel.apply, KrausChannel.adjoint, petzChannel]
  calc
    ∑ k : ι, (σw.sqrt * (Φ.K k)ᴴ * τw.invSqrt) * Y * (σw.sqrt * (Φ.K k)ᴴ * τw.invSqrt)ᴴ
        = ∑ k : ι, σw.sqrt * ((Φ.K k)ᴴ * (τw.invSqrt * Y * τw.invSqrt) * Φ.K k) * σw.sqrt := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hσh, hτh,
        Matrix.mul_assoc]
    _ = σw.sqrt * (∑ k : ι, (Φ.K k)ᴴ * (τw.invSqrt * Y * τw.invSqrt) * Φ.K k) * σw.sqrt := by
      simp only [Matrix.mul_sum, Matrix.sum_mul]

/-- The Petz transpose channel is completely positive (PSD-preserving) and trace-preserving. -/
theorem petz_is_cptp {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) {σmat : Matrix m m ℂ}
    (σw : PosSpectralWitness σmat) (τw : PosSpectralWitness (Φ.apply σmat)) :
    (∑ k : ι, ((petzChannel Φ σw τw).K k)ᴴ * (petzChannel Φ σw τw).K k = 1) ∧
    (∀ X : Matrix n n ℂ, IsPosSemidef X → IsPosSemidef ((petzChannel Φ σw τw).apply X)) ∧
    (∀ X : Matrix n n ℂ, ((petzChannel Φ σw τw).apply X).trace = X.trace) :=
  ⟨(petzChannel Φ σw τw).tp,
   fun _ hX => (petzChannel Φ σw τw).apply_psd hX,
   fun X => (petzChannel Φ σw τw).apply_trace X⟩

/-- The Petz transpose map recovers the reference state `σ` from `Φ(σ)` identically. -/
theorem petz_fixes_reference {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) {σmat : Matrix m m ℂ}
    (σw : PosSpectralWitness σmat) (τw : PosSpectralWitness (Φ.apply σmat)) :
    (petzChannel Φ σw τw).apply (Φ.apply σmat) = σmat := by
  rw [petzChannel_apply, τw.invSqrt_mul_self_mul_invSqrt, Φ.adjoint_one, Matrix.mul_one, σw.sqrt_sq]

/-- Single-Kraus unitary channel `ρ ↦ U ρ Uᴴ`. -/
noncomputable def unitaryChannel {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix m m ℂ) (hU : IsUnitary U) : KrausChannel Unit m m where
  kraus _ := U
  tp := by simp [hU.1]

/-- For any unitary channel `Φ(X) = U X Uᴴ`, the Petz recovery map recovers every operator exactly. -/
theorem petz_unitary_exact_recovery {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix m m ℂ) (hU : IsUnitary U) {σmat : Matrix m m ℂ}
    (σw : PosSpectralWitness σmat)
    (τw : PosSpectralWitness ((unitaryChannel U hU).apply σmat))
    (X : Matrix m m ℂ) :
    (petzChannel (unitaryChannel U hU) σw τw).apply ((unitaryChannel U hU).apply X) = X := by
  let U' : Matrix m m ℂ := U * σw.U
  have hU' : IsUnitary U' := by
    refine ⟨?_, ?_⟩
    · calc
        U'ᴴ * U' = σw.Uᴴ * (Uᴴ * U) * σw.U := by
          simp only [U', Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = σw.Uᴴ * σw.U := by rw [hU.1, Matrix.mul_one]
        _ = 1 := σw.unitary.1
    · calc
        U' * U'ᴴ = U * (σw.U * σw.Uᴴ) * Uᴴ := by
          simp only [U', Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = U * Uᴴ := by rw [σw.unitary.2, Matrix.mul_one]
        _ = 1 := hU.2
  have hApp : (unitaryChannel U hU).apply σmat =
      U' * Matrix.diagonal (fun i => (σw.eigs i : ℂ)) * U'ᴴ := by
    simp only [unitaryChannel, KrausChannel.apply, Finset.univ_unique, Finset.sum_singleton,
      U', Matrix.conjTranspose_mul, Matrix.mul_assoc]
    conv_lhs => rw [σw.decomp]
    simp only [Matrix.mul_assoc]
  let w' : PosSpectralWitness ((unitaryChannel U hU).apply σmat) :=
    { U := U', unitary := hU', eigs := σw.eigs, decomp := hApp, pos := σw.pos }
  have hτinv : τw.invSqrt = U * σw.invSqrt * Uᴴ := by
    rw [τw.invSqrt_eq_of_eq w']
    simp only [w', PosSpectralWitness.invSqrt, SpectralWitness.funcApply, U',
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hPetzK : (petzChannel (unitaryChannel U hU) σw τw).kraus default = Uᴴ := by
    change σw.sqrt * Uᴴ * τw.invSqrt = Uᴴ
    rw [hτinv]
    calc
      σw.sqrt * Uᴴ * (U * σw.invSqrt * Uᴴ)
          = σw.sqrt * ((Uᴴ * U) * σw.invSqrt) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = (σw.sqrt * σw.invSqrt) * Uᴴ := by rw [hU.1, Matrix.one_mul, Matrix.mul_assoc]
      _ = Uᴴ := by rw [σw.sqrt_mul_invSqrt, Matrix.one_mul]
  have hUnitK : (unitaryChannel U hU).kraus default = U := rfl
  simp only [KrausChannel.apply, Finset.univ_unique, Finset.sum_singleton, hPetzK, hUnitK,
    Matrix.conjTranspose_conjTranspose]
  calc
    Uᴴ * (U * X * Uᴴ) * U = (Uᴴ * U) * X * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [hU.1, Matrix.one_mul, Matrix.mul_one]

/-- Dependent sector basis `(α : Λ) × (I α × J α)` for finite-dimensional Type I algebras. -/
abbrev PetzSectorIdx {Λ : Type*} (I J : Λ → Type*) : Type _ :=
  (α : Λ) × (I α × J α)

/-- Membership predicate for the Type I block-diagonal observable algebra `A = ⊕_α M_{I_α} ⊗ I_{J_α}`. -/
def IsSectorLocal {Λ : Type*} (I J : Λ → Type*)
    (M : Matrix (PetzSectorIdx I J) (PetzSectorIdx I J) ℂ) : Prop :=
  (∀ α β i j i' j', α ≠ β → M ⟨α, i, j⟩ ⟨β, i', j'⟩ = 0) ∧
  (∀ α i j i' j', j ≠ j' → M ⟨α, i, j⟩ ⟨α, i', j'⟩ = 0) ∧
  (∀ α i i' j j', M ⟨α, i, j⟩ ⟨α, i', j⟩ = M ⟨α, i, j'⟩ ⟨α, i', j'⟩)

/-- Commutant matrix units `E_{α; j, k} := I_{I_α} ⊗ |j⟩⟨k|`. -/
def sectorCommUnit {Λ : Type*} [DecidableEq Λ] (I J : Λ → Type*)
    [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)]
    (α : Λ) (j k : J α) :
    Matrix (PetzSectorIdx I J) (PetzSectorIdx I J) ℂ :=
  Matrix.of fun p q =>
    if h1 : p.1 = α then
      if h2 : q.1 = α then
        if (h1 ▸ p.2.1 : I α) = (h2 ▸ q.2.1 : I α) ∧ (h1 ▸ p.2.2 : J α) = j ∧ (h2 ▸ q.2.2 : J α) = k
        then 1 else 0
      else 0
    else 0

theorem sectorCommUnit_apply_same {Λ : Type*} [DecidableEq Λ] (I J : Λ → Type*)
    [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)]
    (α : Λ) (j k : J α) (i i' : I α) (j₁ j₂ : J α) :
    sectorCommUnit I J α j k ⟨α, i, j₁⟩ ⟨α, i', j₂⟩ =
      if i = i' ∧ j₁ = j ∧ j₂ = k then 1 else 0 := by
  simp [sectorCommUnit]

theorem sectorCommUnit_apply_ne_left {Λ : Type*} [DecidableEq Λ] (I J : Λ → Type*)
    [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)]
    {α β : Λ} (h : β ≠ α) (j k : J α) (i : I β) (j₁ : J β) (q : PetzSectorIdx I J) :
    sectorCommUnit I J α j k ⟨β, i, j₁⟩ q = 0 := by
  simp [sectorCommUnit, h]

theorem sectorCommUnit_apply_ne_right {Λ : Type*} [DecidableEq Λ] (I J : Λ → Type*)
    [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)]
    {α γ : Λ} (h : γ ≠ α) (j k : J α) (p : PetzSectorIdx I J) (i' : I γ) (j₂ : J γ) :
    sectorCommUnit I J α j k p ⟨γ, i', j₂⟩ = 0 := by
  simp [sectorCommUnit, h]

theorem sectorCommUnit_conjTranspose {Λ : Type*} [DecidableEq Λ] (I J : Λ → Type*)
    [∀ α, DecidableEq (I α)] [∀ α, DecidableEq (J α)]
    (α : Λ) (j k : J α) :
    (sectorCommUnit I J α j k)ᴴ = sectorCommUnit I J α k j := by
  ext ⟨β, i₁, j₁⟩ ⟨γ, i₂, j₂⟩
  rw [Matrix.conjTranspose_apply]
  by_cases hβα : β = α <;> by_cases hγα : γ = α
  · rcases hβα with rfl; rcases hγα with rfl
    simp only [sectorCommUnit_apply_same]
    by_cases h : i₂ = i₁ ∧ j₂ = j ∧ j₁ = k
    · rcases h with ⟨rfl, rfl, rfl⟩; simp
    · have h' : ¬ (i₁ = i₂ ∧ j₁ = k ∧ j₂ = j) := fun ⟨a, b, c⟩ => h ⟨a.symm, c, b⟩
      simp [h, h']
  · simp [sectorCommUnit, hβα, hγα]
  · simp [sectorCommUnit, hβα, hγα]
  · simp [sectorCommUnit, hβα, hγα]

theorem mul_sectorCommUnit_same_apply {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (M : Matrix (PetzSectorIdx I J) (PetzSectorIdx I J) ℂ)
    (α : Λ) (j k : J α) (p : PetzSectorIdx I J) (i₂ : I α) (j₂ : J α) :
    (M * sectorCommUnit I J α j k) p ⟨α, i₂, j₂⟩ =
      if j₂ = k then M p ⟨α, i₂, j⟩ else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj2 : j₂ = k
  · rw [if_pos hj2, Finset.sum_eq_single ⟨α, i₂, j⟩]
    · rw [sectorCommUnit_apply_same, if_pos ⟨rfl, rfl, hj2⟩, mul_one]
    · rintro ⟨δ, i', j'⟩ _ hne
      by_cases hδα : δ = α
      · rcases hδα.symm with rfl
        rw [sectorCommUnit_apply_same]
        split_ifs with hc
        · exfalso; apply hne; rcases hc with ⟨rfl, rfl, _⟩; rfl
        · rw [mul_zero]
      · rw [sectorCommUnit_apply_ne_left I J hδα, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [if_neg hj2]
    refine Finset.sum_eq_zero fun ⟨δ, i', j'⟩ _ => ?_
    by_cases hδα : δ = α
    · rcases hδα.symm with rfl
      rw [sectorCommUnit_apply_same, if_neg (fun h => hj2 h.2.2), mul_zero]
    · rw [sectorCommUnit_apply_ne_left I J hδα, mul_zero]

theorem mul_sectorCommUnit_ne_apply {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (M : Matrix (PetzSectorIdx I J) (PetzSectorIdx I J) ℂ)
    {α γ : Λ} (h : γ ≠ α) (j k : J α) (p : PetzSectorIdx I J) (i₂ : I γ) (j₂ : J γ) :
    (M * sectorCommUnit I J α j k) p ⟨γ, i₂, j₂⟩ = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun _ _ => by rw [sectorCommUnit_apply_ne_right I J h, mul_zero]

theorem sectorCommUnit_mul_same_apply {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (M : Matrix (PetzSectorIdx I J) (PetzSectorIdx I J) ℂ)
    (α : Λ) (j k : J α) (i₁ : I α) (j₁ : J α) (q : PetzSectorIdx I J) :
    (sectorCommUnit I J α j k * M) ⟨α, i₁, j₁⟩ q =
      if j₁ = j then M ⟨α, i₁, k⟩ q else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj1 : j₁ = j
  · rw [if_pos hj1, Finset.sum_eq_single ⟨α, i₁, k⟩]
    · rw [sectorCommUnit_apply_same, if_pos ⟨rfl, hj1, rfl⟩, one_mul]
    · rintro ⟨δ, i', j'⟩ _ hne
      by_cases hδα : δ = α
      · rcases hδα.symm with rfl
        rw [sectorCommUnit_apply_same]
        split_ifs with hc
        · exfalso; apply hne; rcases hc with ⟨rfl, _, rfl⟩; rfl
        · rw [zero_mul]
      · rw [sectorCommUnit_apply_ne_right I J hδα, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [if_neg hj1]
    refine Finset.sum_eq_zero fun ⟨δ, i', j'⟩ _ => ?_
    by_cases hδα : δ = α
    · rcases hδα.symm with rfl
      rw [sectorCommUnit_apply_same, if_neg (fun h => hj1 h.2.1), zero_mul]
    · rw [sectorCommUnit_apply_ne_right I J hδα, zero_mul]

theorem sectorCommUnit_mul_ne_apply {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (M : Matrix (PetzSectorIdx I J) (PetzSectorIdx I J) ℂ)
    {α β : Λ} (h : β ≠ α) (j k : J α) (i₁ : I β) (j₁ : J β) (q : PetzSectorIdx I J) :
    (sectorCommUnit I J α j k * M) ⟨β, i₁, j₁⟩ q = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun _ _ => by rw [sectorCommUnit_apply_ne_left I J h, zero_mul]

theorem isSectorLocal_iff_commute_sectorCommUnit {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (M : Matrix (PetzSectorIdx I J) (PetzSectorIdx I J) ℂ) :
    IsSectorLocal I J M ↔ ∀ α (j k : J α), M * sectorCommUnit I J α j k = sectorCommUnit I J α j k * M := by
  constructor
  · rintro ⟨hOffSec, hOffJ, hEqJ⟩ α j k
    ext ⟨β, i₁, j₁⟩ ⟨γ, i₂, j₂⟩
    by_cases hβα : β = α <;> by_cases hγα : γ = α
    · subst hβα; subst hγα
      rw [mul_sectorCommUnit_same_apply, sectorCommUnit_mul_same_apply]
      split_ifs with hj2 hj1 hj1
      · rw [hj1, hj2]; exact hEqJ _ i₁ i₂ _ _
      · exact hOffJ _ i₁ j₁ i₂ _ hj1
      · exact (hOffJ _ i₁ _ i₂ j₂ (Ne.symm hj2)).symm
      · rfl
    · subst hβα
      rw [mul_sectorCommUnit_ne_apply I J M hγα, sectorCommUnit_mul_same_apply]
      split_ifs
      · exact (hOffSec _ γ i₁ _ i₂ j₂ (Ne.symm hγα)).symm
      · rfl
    · subst hγα
      rw [mul_sectorCommUnit_same_apply, sectorCommUnit_mul_ne_apply I J M hβα]
      split_ifs
      · exact hOffSec β _ i₁ j₁ i₂ _ hβα
      · rfl
    · rw [mul_sectorCommUnit_ne_apply I J M hγα, sectorCommUnit_mul_ne_apply I J M hβα]
  · intro hComm
    refine ⟨?_, ?_, ?_⟩
    · intro α β i j i' j' hαβ
      have hC := congrFun (congrFun (hComm α j j) ⟨α, i, j⟩) ⟨β, i', j'⟩
      rw [mul_sectorCommUnit_ne_apply I J M hαβ.symm, sectorCommUnit_mul_same_apply, if_pos rfl] at hC
      exact hC.symm
    · intro α i j i' j' hjj'
      have hC := congrFun (congrFun (hComm α j j) ⟨α, i, j⟩) ⟨α, i', j'⟩
      rw [mul_sectorCommUnit_same_apply, if_neg hjj'.symm, sectorCommUnit_mul_same_apply, if_pos rfl] at hC
      exact hC.symm
    · intro α i i' j j'
      have hC := congrFun (congrFun (hComm α j j') ⟨α, i, j⟩) ⟨α, i', j'⟩
      rw [mul_sectorCommUnit_same_apply, if_pos rfl, sectorCommUnit_mul_same_apply, if_pos rfl] at hC
      exact hC

theorem IsSectorLocal.mul {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    {M N : Matrix (PetzSectorIdx I J) (PetzSectorIdx I J) ℂ}
    (hM : IsSectorLocal I J M) (hN : IsSectorLocal I J N) :
    IsSectorLocal I J (M * N) := by
  rw [isSectorLocal_iff_commute_sectorCommUnit] at hM hN ⊢
  intro α j k
  calc
    (M * N) * sectorCommUnit I J α j k
        = M * (N * sectorCommUnit I J α j k) := Matrix.mul_assoc _ _ _
    _ = M * (sectorCommUnit I J α j k * N) := by rw [hN α j k]
    _ = (M * sectorCommUnit I J α j k) * N := (Matrix.mul_assoc _ _ _).symm
    _ = (sectorCommUnit I J α j k * M) * N := by rw [hM α j k]
    _ = sectorCommUnit I J α j k * (M * N) := Matrix.mul_assoc _ _ _

theorem IsSectorLocal.funcApply {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    {A : Matrix (PetzSectorIdx I J) (PetzSectorIdx I J) ℂ}
    (hA : IsSectorLocal I J A) (w : SpectralWitness A) (f : ℝ → ℝ) :
    IsSectorLocal I J (w.funcApply f) := by
  rw [isSectorLocal_iff_commute_sectorCommUnit] at hA ⊢
  intro α j k
  exact (w.commute_funcApply (hA α j k).symm f).symm

/-- Trace-preserving conditional expectation `E_A` onto `IsSectorLocal I J` as a `KrausChannel`. -/
noncomputable def sectorCondExpKraus {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)] :
    KrausChannel ((α : Λ) × (J α × J α)) (PetzSectorIdx I J) (PetzSectorIdx I J) where
  kraus e := ((1 / Real.sqrt (Fintype.card (J e.1) : ℝ) : ℝ) : ℂ) • sectorCommUnit I J e.1 e.2.1 e.2.2
  tp := by
    ext ⟨β, i₁, j₁⟩ ⟨γ, i₂, j₂⟩
    rw [Matrix.sum_apply]
    simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      sectorCommUnit_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_apply, smul_eq_mul]
    rw [Fintype.sum_sigma]
    have hInner : ∀ α : Λ,
        ∑ p : J α × J α,
          ((1 / Real.sqrt (Fintype.card (J α) : ℝ) : ℝ) : ℂ) *
              (((1 / Real.sqrt (Fintype.card (J α) : ℝ) : ℝ) : ℂ) *
                (sectorCommUnit I J α p.2 p.1 * sectorCommUnit I J α p.1 p.2) ⟨β, i₁, j₁⟩ ⟨γ, i₂, j₂⟩) =
        if (⟨β, i₁, j₁⟩ : PetzSectorIdx I J) = ⟨γ, i₂, j₂⟩ ∧ β = α then 1 else 0 := by
      intro α
      by_cases hβα : β = α <;> by_cases hγα : γ = α
      · cases hβα; cases hγα
        rw [Fintype.sum_prod_type]
        have hsq : ((1 / Real.sqrt (Fintype.card (J β) : ℝ) : ℝ) : ℂ) *
            ((1 / Real.sqrt (Fintype.card (J β) : ℝ) : ℝ) : ℂ) =
            ((1 / (Fintype.card (J β) : ℝ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]
          congr 1
          rw [one_div_mul_one_div, Real.mul_self_sqrt (Nat.cast_nonneg _)]
        have hterm : ∀ j k : J β,
            (sectorCommUnit I J β k j * sectorCommUnit I J β j k) ⟨β, i₁, j₁⟩ ⟨β, i₂, j₂⟩ =
            if i₁ = i₂ ∧ j₁ = k ∧ j₂ = k then 1 else 0 := fun j k => by
          by_cases hi : i₁ = i₂ <;> by_cases hj1 : j₁ = k <;> by_cases hj2 : j₂ = k <;>
            simp [sectorCommUnit_mul_same_apply, sectorCommUnit_apply_same, hi, hj1, hj2]
        have hterm2 : ∀ j k : J β,
            ((1 / Real.sqrt (Fintype.card (J β) : ℝ) : ℝ) : ℂ) *
              (((1 / Real.sqrt (Fintype.card (J β) : ℝ) : ℝ) : ℂ) *
                (sectorCommUnit I J β k j * sectorCommUnit I J β j k) ⟨β, i₁, j₁⟩ ⟨β, i₂, j₂⟩) =
              ((1 / (Fintype.card (J β) : ℝ) : ℝ) : ℂ) *
                (if i₁ = i₂ ∧ j₁ = k ∧ j₂ = k then 1 else 0) := fun j k => by
          rw [← mul_assoc, hsq, hterm]
        simp_rw [hterm2]
        have hsum_k : ∀ j : J β,
            (∑ k : J β, ((1 / (Fintype.card (J β) : ℝ) : ℝ) : ℂ) *
              (if i₁ = i₂ ∧ j₁ = k ∧ j₂ = k then 1 else 0)) =
            if i₁ = i₂ ∧ j₁ = j₂ then ((1 / (Fintype.card (J β) : ℝ) : ℝ) : ℂ) else 0 := fun j => by
          by_cases hc : i₁ = i₂ ∧ j₁ = j₂
          · rcases hc with ⟨rfl, rfl⟩
            rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single j₁]
            · rw [if_pos ⟨rfl, rfl, rfl⟩, mul_one]
            · intro k _ hkne; rw [if_neg (fun h => hkne h.2.1.symm), mul_zero]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · rw [if_neg hc]
            refine Finset.sum_eq_zero fun k _ => ?_
            have hnot : ¬ (i₁ = i₂ ∧ j₁ = k ∧ j₂ = k) := by
              rintro ⟨hi, hj1, hj2⟩; exact hc ⟨hi, hj1.trans hj2.symm⟩
            rw [if_neg hnot, mul_zero]
        rw [Finset.sum_congr rfl fun j _ => hsum_k j]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        by_cases hc : i₁ = i₂ ∧ j₁ = j₂
        · rcases hc with ⟨rfl, rfl⟩
          rw [if_pos ⟨rfl, rfl⟩, if_pos (by simp)]
          have hcard : (Fintype.card (J β) : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
          field_simp [hcard]
        · rw [if_neg hc, mul_zero, if_neg]
          rintro ⟨hEq, _⟩
          cases hEq
          exact hc ⟨rfl, rfl⟩
      · rw [if_neg (fun h => by rcases h with ⟨hEq, rfl⟩; cases hEq; exact hγα rfl)]
        exact Finset.sum_eq_zero fun p _ => by
          rw [mul_sectorCommUnit_ne_apply I J _ hγα, mul_zero, mul_zero]
      · rw [if_neg (fun h => hβα h.2)]
        exact Finset.sum_eq_zero fun p _ => by
          rw [sectorCommUnit_mul_ne_apply I J _ hβα, mul_zero, mul_zero]
      · rw [if_neg (fun h => hβα h.2)]
        exact Finset.sum_eq_zero fun p _ => by
          rw [sectorCommUnit_mul_ne_apply I J _ hβα, mul_zero, mul_zero]
    simp_rw [hInner]
    by_cases hEq : (⟨β, i₁, j₁⟩ : PetzSectorIdx I J) = ⟨γ, i₂, j₂⟩
    · rw [hEq, Matrix.one_apply_eq, Finset.sum_eq_single β]
      · rw [if_pos ⟨rfl, rfl⟩]
      · intro α _ hne; rw [if_neg (fun h => hne h.2.symm)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [Matrix.one_apply_ne hEq]
      refine Finset.sum_eq_zero fun α _ => ?_
      rw [if_neg (fun h => hEq h.1)]

theorem sectorCondExp_adjoint_eq_apply {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    (Y : Matrix (PetzSectorIdx I J) (PetzSectorIdx I J) ℂ) :
    (sectorCondExpKraus I J).adjoint Y = (sectorCondExpKraus I J).apply Y := by
  simp only [KrausChannel.adjoint, KrausChannel.apply, sectorCondExpKraus]
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    sectorCommUnit_conjTranspose, Matrix.smul_mul, Matrix.mul_smul]

theorem sectorCondExp_fixes_local {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    {M : Matrix (PetzSectorIdx I J) (PetzSectorIdx I J) ℂ}
    (hM : IsSectorLocal I J M) :
    (sectorCondExpKraus I J).apply M = M := by
  have hcomm := (isSectorLocal_iff_commute_sectorCommUnit I J M).mp hM
  have hApply1 : (sectorCondExpKraus I J).apply 1 = 1 := by
    rw [← sectorCondExp_adjoint_eq_apply, (sectorCondExpKraus I J).adjoint_one]
  calc
    (sectorCondExpKraus I J).apply M
        = ∑ e : (α : Λ) × J α × J α,
            M * ((sectorCondExpKraus I J).K e * ((sectorCondExpKraus I J).K e)ᴴ) := by
      simp only [KrausChannel.apply, KrausChannel.K, sectorCondExpKraus]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (sectorCommUnit I J e.1 e.2.1 e.2.2) M _, ← hcomm e.1 e.2.1 e.2.2,
        Matrix.mul_assoc]
    _ = M * (sectorCondExpKraus I J).apply 1 := by
      simp only [KrausChannel.apply, KrausChannel.K, Matrix.mul_one, Matrix.mul_sum]
    _ = M := by rw [hApply1, Matrix.mul_one]

/-- Exact Petz recovery for the Type I conditional expectation `E_A` whenever `σ ∈ A` and `ρ ∈ A`. -/
theorem petz_condExp_exact_recovery {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    (σ : DensityState (PetzSectorIdx I J)) (hσ : IsSectorLocal I J σ.mat)
    (σw : PosSpectralWitness σ.mat)
    (τw : PosSpectralWitness ((sectorCondExpKraus I J).apply σ.mat))
    {ρ : Matrix (PetzSectorIdx I J) (PetzSectorIdx I J) ℂ} (hρ : IsSectorLocal I J ρ) :
    (petzChannel (sectorCondExpKraus I J) σw τw).apply ((sectorCondExpKraus I J).apply ρ) = ρ := by
  have hτ_eq : (sectorCondExpKraus I J).apply σ.mat = σ.mat := sectorCondExp_fixes_local I J hσ
  have hρ_eq : (sectorCondExpKraus I J).apply ρ = ρ := sectorCondExp_fixes_local I J hρ
  let τw' : PosSpectralWitness σ.mat :=
    { U := τw.U, unitary := τw.unitary, eigs := τw.eigs, decomp := hτ_eq.symm.trans τw.decomp, pos := τw.pos }
  have hτinv : τw.invSqrt = σw.invSqrt := by
    change τw'.invSqrt = σw.invSqrt
    exact τw'.invSqrt_eq_of_eq σw
  have hσinv_loc : IsSectorLocal I J σw.invSqrt := hσ.funcApply I J σw.toSpectralWitness _
  have hMid_loc : IsSectorLocal I J (σw.invSqrt * ρ * σw.invSqrt) :=
    (hσinv_loc.mul I J hρ).mul I J hσinv_loc
  rw [petzChannel_apply, hρ_eq, hτinv, sectorCondExp_adjoint_eq_apply,
    sectorCondExp_fixes_local I J hMid_loc]
  calc
    σw.sqrt * (σw.invSqrt * ρ * σw.invSqrt) * σw.sqrt
        = (σw.sqrt * σw.invSqrt) * ρ * (σw.invSqrt * σw.sqrt) := by simp only [Matrix.mul_assoc]
    _ = ρ := by rw [σw.sqrt_mul_invSqrt, σw.invSqrt_mul_sqrt, Matrix.one_mul, Matrix.mul_one]

/-- Raw rank-deficient Petz Kraus operators `R_k := σ_+^{1/2} K_kᴴ (τ^+)^{1/2}`. -/
noncomputable def petzSupportKraus {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) {σmat : Matrix m m ℂ}
    (σw : SpectralWitness σmat) (τw : SpectralWitness (Φ.apply σmat)) (k : ι) :
    Matrix m n ℂ :=
  sqrtPos σw * (Φ.K k)ᴴ * pinvSqrtPos τw

theorem petzSupportKraus_sum_mul {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) {σmat : Matrix m m ℂ}
    (σw : SpectralWitness σmat) (τw : SpectralWitness (Φ.apply σmat))
    (hσ : IsPosSemidef σmat) (hτ : IsPosSemidef (Φ.apply σmat)) :
    ∑ k : ι, (petzSupportKraus Φ σw τw k)ᴴ * petzSupportKraus Φ σw τw k = supportProj τw := by
  have hσh : (sqrtPos σw)ᴴ = sqrtPos σw := (sqrtPos_isHermitian σw).eq
  have hτh : (pinvSqrtPos τw)ᴴ = pinvSqrtPos τw := (pinvSqrtPos_isHermitian τw).eq
  calc
    ∑ k : ι, (petzSupportKraus Φ σw τw k)ᴴ * petzSupportKraus Φ σw τw k
        = ∑ k : ι, pinvSqrtPos τw * (Φ.K k * (sqrtPos σw * sqrtPos σw) * (Φ.K k)ᴴ) * pinvSqrtPos τw := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [petzSupportKraus, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hσh, hτh, Matrix.mul_assoc]
    _ = pinvSqrtPos τw * (∑ k : ι, Φ.K k * σmat * (Φ.K k)ᴴ) * pinvSqrtPos τw := by
      simp only [sqrtPos_sq σw hσ, Matrix.mul_sum, Matrix.sum_mul]
    _ = pinvSqrtPos τw * Φ.apply σmat * pinvSqrtPos τw := rfl
    _ = supportProj τw := pinvSqrtPos_mul_self_mul_pinvSqrtPos τw hτ

/-- Rank-deficient CPTP Petz transpose channel `petzSupportChannel` (`ι ⊕ n` Kraus operators),
completing `1 - supportProj τw` on `Sum.inr j` via `|u₀⟩⟨e_j| (1 - P_τ)` so `∑ Kᴴ K = 1` holds
genuinely while vanishing cleanly on all states supported inside `supp(Φ(σ))`. -/
noncomputable def petzSupportChannel {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Nonempty m]
    (Φ : KrausChannel ι m n) {σmat : Matrix m m ℂ}
    (σw : SpectralWitness σmat) (τw : SpectralWitness (Φ.apply σmat))
    (hσ : IsPosSemidef σmat) (hτ : IsPosSemidef (Φ.apply σmat)) :
    KrausChannel (ι ⊕ n) n m where
  kraus
    | Sum.inl k => petzSupportKraus Φ σw τw k
    | Sum.inr j =>
        Matrix.vecMulVec (Pi.single (Classical.arbitrary m) (1 : ℂ))
          (fun r => star ((1 - supportProj τw) r j))
  tp := by
    let u₀ : m → ℂ := Pi.single (Classical.arbitrary m) (1 : ℂ)
    let Q : Matrix n n ℂ := 1 - supportProj τw
    have hQh : Qᴴ = Q := (one_sub_supportProj_isHermitian τw).eq
    have hQsq : Q * Q = Q := one_sub_supportProj_sq τw
    have hu₀ : ∑ r : m, star (u₀ r) * u₀ r = 1 := by
      rw [Finset.sum_eq_single (Classical.arbitrary m)]
      · simp [u₀]
      · intro r _ hr; simp [u₀, hr]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hInl : ∑ k : ι, (petzSupportKraus Φ σw τw k)ᴴ * petzSupportKraus Φ σw τw k =
        supportProj τw :=
      petzSupportKraus_sum_mul Φ σw τw hσ hτ
    have hInr : ∑ j : n,
        (Matrix.vecMulVec u₀ (fun r => star (Q r j)))ᴴ *
          Matrix.vecMulVec u₀ (fun r => star (Q r j)) = Q := by
      ext a b
      rw [Matrix.sum_apply]
      have hterm : ∀ j : n,
          ((Matrix.vecMulVec u₀ (fun r => star (Q r j)))ᴴ *
            Matrix.vecMulVec u₀ (fun r => star (Q r j))) a b = Q a j * Q j b := fun j => by
        rw [Matrix.mul_apply]
        simp only [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, star_mul, star_star]
        have hfact : ∑ r : m, (Q a j * star (u₀ r)) * (u₀ r * star (Q b j)) =
            (∑ r : m, star (u₀ r) * u₀ r) * (Q a j * star (Q b j)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hfact, hu₀, one_mul]
        have hQb : star (Q b j) = Q j b := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hQh j) b
        rw [hQb]
      simp_rw [hterm]
      rw [← Matrix.mul_apply, hQsq]
    rw [Fintype.sum_sum_type, hInl, hInr]
    simp [Q]

theorem petzSupportChannel_apply_of_supportProj {ι m n : Type*} [Fintype ι] [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] [Nonempty m]
    (Φ : KrausChannel ι m n) {σmat : Matrix m m ℂ}
    (σw : SpectralWitness σmat) (τw : SpectralWitness (Φ.apply σmat))
    (hσ : IsPosSemidef σmat) (hτ : IsPosSemidef (Φ.apply σmat))
    {Y : Matrix n n ℂ} (hY : supportProj τw * Y * supportProj τw = Y) :
    (petzSupportChannel Φ σw τw hσ hτ).apply Y =
      sqrtPos σw * Φ.adjoint (pinvSqrtPos τw * Y * pinvSqrtPos τw) * sqrtPos σw := by
  let u₀ : m → ℂ := Pi.single (Classical.arbitrary m) (1 : ℂ)
  let Q : Matrix n n ℂ := 1 - supportProj τw
  have hQh : Qᴴ = Q := (one_sub_supportProj_isHermitian τw).eq
  have hQYQ : Q * Y * Q = 0 := by
    calc
      Q * Y * Q = Q * (supportProj τw * Y * supportProj τw) * Q := by rw [hY]
      _ = (Q * supportProj τw) * Y * (supportProj τw * Q) := by simp only [Matrix.mul_assoc]
      _ = 0 := by
        rw [one_sub_supportProj_mul_supportProj τw, supportProj_mul_one_sub_supportProj τw]
        simp
  have hInr0 : ∀ j : n,
      Matrix.vecMulVec u₀ (fun r => star (Q r j)) * Y *
        (Matrix.vecMulVec u₀ (fun r => star (Q r j)))ᴴ = 0 := fun j => by
    ext a b
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hterm : ∑ d : n,
        (Matrix.vecMulVec u₀ (fun r => star (Q r j)) * Y) a d *
          (Matrix.vecMulVec u₀ (fun r => star (Q r j)))ᴴ d b =
        u₀ a * star (u₀ b) * (Q * Y * Q) j j := by
      have hleft : ∀ d : n,
          (Matrix.vecMulVec u₀ (fun r => star (Q r j)) * Y) a d = u₀ a * (Q * Y) j d := fun d => by
        rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hQc : star (Q c j) = Q j c := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hQh j) c
        simp only [Matrix.vecMulVec_apply, hQc, mul_assoc]
      simp_rw [hleft, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, star_mul, star_star]
      calc
        ∑ d : n, u₀ a * (Q * Y) j d * (Q d j * star (u₀ b))
            = u₀ a * star (u₀ b) * ∑ d : n, (Q * Y) j d * Q d j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by ring
        _ = u₀ a * star (u₀ b) * (Q * Y * Q) j j := by rw [Matrix.mul_apply]
    rw [hterm, hQYQ, Matrix.zero_apply, mul_zero]
  have hσh : (sqrtPos σw)ᴴ = sqrtPos σw := (sqrtPos_isHermitian σw).eq
  have hτh : (pinvSqrtPos τw)ᴴ = pinvSqrtPos τw := (pinvSqrtPos_isHermitian τw).eq
  simp only [KrausChannel.apply, KrausChannel.adjoint, Fintype.sum_sum_type]
  have hSumInr0 :
      (∑ j : n,
        (petzSupportChannel Φ σw τw hσ hτ).kraus (Sum.inr j) * Y *
          ((petzSupportChannel Φ σw τw hσ hτ).kraus (Sum.inr j))ᴴ) = 0 :=
    Finset.sum_eq_zero fun j _ => hInr0 j
  rw [hSumInr0, add_zero]
  change ∑ k : ι, petzSupportKraus Φ σw τw k * Y * (petzSupportKraus Φ σw τw k)ᴴ = _
  calc
    ∑ k : ι, petzSupportKraus Φ σw τw k * Y * (petzSupportKraus Φ σw τw k)ᴴ
        = ∑ k : ι, sqrtPos σw * ((Φ.K k)ᴴ * (pinvSqrtPos τw * Y * pinvSqrtPos τw) * Φ.K k) * sqrtPos σw := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [petzSupportKraus, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hσh, hτh, Matrix.mul_assoc]
    _ = sqrtPos σw * (∑ k : ι, (Φ.K k)ᴴ * (pinvSqrtPos τw * Y * pinvSqrtPos τw) * Φ.K k) * sqrtPos σw := by
      simp only [Matrix.mul_sum, Matrix.sum_mul]

theorem petzSupportChannel_apply_of_supportSub {ι m n : Type*} [Fintype ι] [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] [Nonempty m]
    (Φ : KrausChannel ι m n) {σmat : Matrix m m ℂ}
    (σw : SpectralWitness σmat) (τw : SpectralWitness (Φ.apply σmat))
    (hσ : IsPosSemidef σmat) (hτ : IsPosSemidef (Φ.apply σmat))
    {Y : Matrix n n ℂ} (hY : IsPosSemidef Y) (hsupp : SupportSub Y (Φ.apply σmat)) :
    (petzSupportChannel Φ σw τw hσ hτ).apply Y =
      sqrtPos σw * Φ.adjoint (pinvSqrtPos τw * Y * pinvSqrtPos τw) * sqrtPos σw :=
  petzSupportChannel_apply_of_supportProj Φ σw τw hσ hτ
    (supportProj_conj_eq_self_of_supportSub hY hτ hsupp τw)

theorem petzSupport_is_cptp {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Nonempty m]
    (Φ : KrausChannel ι m n) {σmat : Matrix m m ℂ}
    (σw : SpectralWitness σmat) (τw : SpectralWitness (Φ.apply σmat))
    (hσ : IsPosSemidef σmat) (hτ : IsPosSemidef (Φ.apply σmat)) :
    (∑ k : ι ⊕ n, ((petzSupportChannel Φ σw τw hσ hτ).K k)ᴴ *
      (petzSupportChannel Φ σw τw hσ hτ).K k = 1) ∧
    (∀ X : Matrix n n ℂ, IsPosSemidef X →
      IsPosSemidef ((petzSupportChannel Φ σw τw hσ hτ).apply X)) ∧
    (∀ X : Matrix n n ℂ, ((petzSupportChannel Φ σw τw hσ hτ).apply X).trace = X.trace) :=
  ⟨(petzSupportChannel Φ σw τw hσ hτ).tp,
   fun _ hX => (petzSupportChannel Φ σw τw hσ hτ).apply_psd hX,
   fun X => (petzSupportChannel Φ σw τw hσ hτ).apply_trace X⟩

/-- Rank-deficient Petz recovery fixes any PSD matrix `σmat`: `R_{σ,Φ}(Φ(σ)) = σ`. -/
theorem petzSupport_fixes_reference_mat {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Nonempty m]
    (Φ : KrausChannel ι m n) {σmat : Matrix m m ℂ}
    (σw : SpectralWitness σmat) (τw : SpectralWitness (Φ.apply σmat))
    (hσ : IsPosSemidef σmat) :
    (petzSupportChannel Φ σw τw hσ (Φ.apply_psd hσ)).apply (Φ.apply σmat) = σmat := by
  have hτ : IsPosSemidef (Φ.apply σmat) := Φ.apply_psd hσ
  have hProj : supportProj τw * Φ.apply σmat * supportProj τw = Φ.apply σmat := by
    rw [supportProj_mul_self τw hτ, self_mul_supportProj τw hτ]
  rw [petzSupportChannel_apply_of_supportProj Φ σw τw hσ hτ hProj,
    pinvSqrtPos_mul_self_mul_pinvSqrtPos τw hτ]
  let Q : Matrix n n ℂ := 1 - supportProj τw
  have hQ_psd : IsPosSemidef Q := one_sub_supportProj_psd τw
  have hAdjQ_psd : IsPosSemidef (Φ.adjoint Q) := Φ.adjoint_psd hQ_psd
  have hProd_psd : IsPosSemidef (sqrtPos σw * Φ.adjoint Q * sqrtPos σw) := by
    simpa only [(sqrtPos_isHermitian σw).eq] using hAdjQ_psd.conj_right (sqrtPos σw)
  have hProd_tr : (sqrtPos σw * Φ.adjoint Q * sqrtPos σw).trace = 0 := by
    calc
      (sqrtPos σw * Φ.adjoint Q * sqrtPos σw).trace
          = (Φ.adjoint Q * (sqrtPos σw * sqrtPos σw)).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      _ = (Φ.adjoint Q * σmat).trace := by rw [sqrtPos_sq σw hσ]
      _ = (Q * Φ.apply σmat).trace := Φ.trace_adjoint_eq Q σmat
      _ = 0 := by rw [one_sub_supportProj_mul_self τw hτ, Matrix.trace_zero]
  have hProd_zero : sqrtPos σw * Φ.adjoint Q * sqrtPos σw = 0 :=
    hProd_psd.eq_zero_of_trace_eq_zero hProd_tr
  have hAdj_sub : Φ.adjoint Q = 1 - Φ.adjoint (supportProj τw) := by
    simp only [Q, KrausChannel.adjoint, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Finset.sum_sub_distrib]
    congr 1
    exact Φ.tp
  rw [hAdj_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, sqrtPos_sq σw hσ] at hProd_zero
  exact (sub_eq_zero.mp hProd_zero).symm

/-- Every `DensityState` (rank-deficient or full-rank) is fixed identically by `petzSupportChannel`. -/
theorem petzSupport_fixes_reference {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) (σ : DensityState m)
    (σw : SpectralWitness σ.mat) (τw : SpectralWitness (Φ.apply σ.mat)) :
    (letI := σ.nonempty
     petzSupportChannel Φ σw τw σ.psd (Φ.apply_psd σ.psd)).apply (Φ.apply σ.mat) = σ.mat := by
  letI := σ.nonempty
  exact petzSupport_fixes_reference_mat Φ σw τw σ.psd

theorem petzSupport_eq_petzChannel_on_pos {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Nonempty m]
    (Φ : KrausChannel ι m n) {σmat : Matrix m m ℂ}
    (σw : PosSpectralWitness σmat) (τw : PosSpectralWitness (Φ.apply σmat))
    (Y : Matrix n n ℂ) :
    (petzSupportChannel Φ σw.toSpectralWitness τw.toSpectralWitness
      σw.isPosDef.psd τw.isPosDef.psd).apply Y = (petzChannel Φ σw τw).apply Y := by
  have hProj : supportProj τw.toSpectralWitness * Y * supportProj τw.toSpectralWitness = Y := by
    rw [τw.supportProj_eq_one, Matrix.one_mul, Matrix.mul_one]
  rw [petzSupportChannel_apply_of_supportProj _ _ _ _ _ hProj, petzChannel_apply,
    σw.sqrtPos_eq_sqrt, τw.pinvSqrtPos_eq_invSqrt]

/-- Rank-deficient Petz exact recovery for unitary channels on any supported PSD operator `ρ`. -/
theorem petzSupport_unitary_exact_recovery {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (U : Matrix m m ℂ) (hU : IsUnitary U) {σmat : Matrix m m ℂ}
    (hσ : IsPosSemidef σmat) (σw : SpectralWitness σmat)
    (τw : SpectralWitness ((unitaryChannel U hU).apply σmat))
    {ρ : Matrix m m ℂ} (hρ : IsPosSemidef ρ) (hsupp : SupportSub ρ σmat) :
    (petzSupportChannel (unitaryChannel U hU) σw τw hσ
      ((unitaryChannel U hU).apply_psd hσ)).apply ((unitaryChannel U hU).apply ρ) = ρ := by
  let U' : Matrix m m ℂ := U * σw.U
  have hU' : IsUnitary U' := by
    refine ⟨?_, ?_⟩
    · calc
        U'ᴴ * U' = σw.Uᴴ * (Uᴴ * U) * σw.U := by
          simp only [U', Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = σw.Uᴴ * σw.U := by rw [hU.1, Matrix.mul_one]
        _ = 1 := σw.unitary.1
    · calc
        U' * U'ᴴ = U * (σw.U * σw.Uᴴ) * Uᴴ := by
          simp only [U', Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = U * Uᴴ := by rw [σw.unitary.2, Matrix.mul_one]
        _ = 1 := hU.2
  have hApp : (unitaryChannel U hU).apply σmat =
      U' * Matrix.diagonal (fun i => (σw.eigs i : ℂ)) * U'ᴴ := by
    simp only [unitaryChannel, KrausChannel.apply, Finset.univ_unique, Finset.sum_singleton,
      U', Matrix.conjTranspose_mul, Matrix.mul_assoc]
    conv_lhs => rw [σw.decomp]
    simp only [Matrix.mul_assoc]
  let w' : SpectralWitness ((unitaryChannel U hU).apply σmat) :=
    { U := U', unitary := hU', eigs := σw.eigs, decomp := hApp }
  have hτ_pinv : pinvSqrtPos τw = U * pinvSqrtPos σw * Uᴴ := by
    rw [pinvSqrtPos, SpectralWitness.pinvSqrtPos,
      SpectralWitness.funcApply_eq_of_witnesses τw w']
    simp only [w', pinvSqrtPos, SpectralWitness.pinvSqrtPos, SpectralWitness.funcApply, U',
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hτ_proj : supportProj τw = U * supportProj σw * Uᴴ := by
    rw [supportProj, SpectralWitness.supportProj,
      SpectralWitness.funcApply_eq_of_witnesses τw w']
    simp only [w', supportProj, SpectralWitness.supportProj, SpectralWitness.funcApply, U',
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hρ_proj : supportProj σw * ρ * supportProj σw = ρ :=
    supportProj_conj_eq_self_of_supportSub hρ hσ hsupp σw
  have hAppρ : (unitaryChannel U hU).apply ρ = U * ρ * Uᴴ := by
    simp [unitaryChannel, KrausChannel.apply]
  have hY_proj : supportProj τw * ((unitaryChannel U hU).apply ρ) * supportProj τw =
      (unitaryChannel U hU).apply ρ := by
    rw [hτ_proj, hAppρ]
    calc
      (U * supportProj σw * Uᴴ) * (U * ρ * Uᴴ) * (U * supportProj σw * Uᴴ)
          = U * supportProj σw * (Uᴴ * U) * ρ * (Uᴴ * U) * supportProj σw * Uᴴ := by
        simp only [Matrix.mul_assoc]
      _ = U * (supportProj σw * ρ * supportProj σw) * Uᴴ := by
        rw [hU.1, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * ρ * Uᴴ := by rw [hρ_proj]
  rw [petzSupportChannel_apply_of_supportProj _ _ _ _ _ hY_proj, hAppρ, hτ_pinv]
  have hAdj : ∀ Y : Matrix m m ℂ, (unitaryChannel U hU).adjoint Y = Uᴴ * Y * U := fun Y => by
    simp [unitaryChannel, KrausChannel.adjoint]
  rw [hAdj]
  calc
    sqrtPos σw * (Uᴴ * ((U * pinvSqrtPos σw * Uᴴ) * (U * ρ * Uᴴ) * (U * pinvSqrtPos σw * Uᴴ)) * U) *
        sqrtPos σw
        = sqrtPos σw * ((Uᴴ * U) * pinvSqrtPos σw * (Uᴴ * U) * ρ * (Uᴴ * U) * pinvSqrtPos σw *
            (Uᴴ * U)) * sqrtPos σw := by
      simp only [Matrix.mul_assoc]
    _ = (sqrtPos σw * pinvSqrtPos σw) * ρ * (pinvSqrtPos σw * sqrtPos σw) := by
      rw [hU.1, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = supportProj σw * ρ * supportProj σw := by
      rw [sqrtPos_mul_pinvSqrtPos, pinvSqrtPos_mul_sqrtPos]
    _ = ρ := hρ_proj

/-- Rank-deficient exact Petz recovery for the Type I conditional expectation `E_A` whenever
`σ ∈ A`, `ρ ∈ A`, and `SupportSub ρ σ.mat`. -/
theorem petzSupport_condExp_exact_recovery {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    (σ : DensityState (PetzSectorIdx I J)) (hσ : IsSectorLocal I J σ.mat)
    (σw : SpectralWitness σ.mat)
    (τw : SpectralWitness ((sectorCondExpKraus I J).apply σ.mat))
    {ρ : Matrix (PetzSectorIdx I J) (PetzSectorIdx I J) ℂ}
    (hρ_psd : IsPosSemidef ρ) (hρ : IsSectorLocal I J ρ) (hsupp : SupportSub ρ σ.mat) :
    (letI := σ.nonempty
     petzSupportChannel (sectorCondExpKraus I J) σw τw σ.psd
       ((sectorCondExpKraus I J).apply_psd σ.psd)).apply ((sectorCondExpKraus I J).apply ρ) = ρ := by
  letI := σ.nonempty
  have hτ_eq : (sectorCondExpKraus I J).apply σ.mat = σ.mat := sectorCondExp_fixes_local I J hσ
  have hρ_eq : (sectorCondExpKraus I J).apply ρ = ρ := sectorCondExp_fixes_local I J hρ
  let τw' : SpectralWitness σ.mat :=
    { U := τw.U, unitary := τw.unitary, eigs := τw.eigs, decomp := hτ_eq.symm.trans τw.decomp }
  have hτinv : pinvSqrtPos τw = pinvSqrtPos σw := by
    have h1 : pinvSqrtPos τw = τw'.funcApply (fun x => if 0 < x then (Real.sqrt x)⁻¹ else 0) := by
      simp only [pinvSqrtPos, SpectralWitness.pinvSqrtPos, SpectralWitness.funcApply, τw']
    exact h1.trans (SpectralWitness.funcApply_eq_of_witnesses τw' σw _)
  have hτproj : supportProj τw = supportProj σw := by
    have h1 : supportProj τw = τw'.funcApply (fun x => if 0 < x then 1 else 0) := by
      simp only [supportProj, SpectralWitness.supportProj, SpectralWitness.funcApply, τw']
    exact h1.trans (SpectralWitness.funcApply_eq_of_witnesses τw' σw _)
  have hρ_proj : supportProj σw * ρ * supportProj σw = ρ :=
    supportProj_conj_eq_self_of_supportSub hρ_psd σ.psd hsupp σw
  have hY_proj : supportProj τw * ((sectorCondExpKraus I J).apply ρ) * supportProj τw =
      (sectorCondExpKraus I J).apply ρ := by
    rw [hρ_eq, hτproj, hρ_proj]
  have hσinv_loc : IsSectorLocal I J (pinvSqrtPos σw) := hσ.funcApply I J σw _
  have hMid_loc : IsSectorLocal I J (pinvSqrtPos σw * ρ * pinvSqrtPos σw) :=
    (hσinv_loc.mul I J hρ).mul I J hσinv_loc
  rw [petzSupportChannel_apply_of_supportProj _ _ _ _ _ hY_proj, hρ_eq, hτinv,
    sectorCondExp_adjoint_eq_apply, sectorCondExp_fixes_local I J hMid_loc]
  calc
    sqrtPos σw * (pinvSqrtPos σw * ρ * pinvSqrtPos σw) * sqrtPos σw
        = (sqrtPos σw * pinvSqrtPos σw) * ρ * (pinvSqrtPos σw * sqrtPos σw) := by
      simp only [Matrix.mul_assoc]
    _ = supportProj σw * ρ * supportProj σw := by
      rw [sqrtPos_mul_pinvSqrtPos, pinvSqrtPos_mul_sqrtPos]
    _ = ρ := hρ_proj

/-- Qubit amplitude damping channel `Φ_γ` at damping parameter `γ = 1/2`. -/
noncomputable def ampDampHalfChannel : KrausChannel Bool (Fin 2) (Fin 2) where
  kraus b :=
    if b then !![0, (1 / Real.sqrt 2 : ℂ); 0, 0]
    else !![1, 0; 0, (1 / Real.sqrt 2 : ℂ)]
  tp := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have h2sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by rw [sq, h2]
    have h2ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    ext i j
    simp only [Fintype.sum_bool, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> (simp; try (field_simp [h2ne]; simp [h2sq]; norm_num))

/-- Rank-deficient Petz witness on `Fin 2`: `σ = |0⟩⟨0|` is NOT positive definite, yet
`petzSupportChannel` recovers `σ` exactly from `ampDampHalfChannel(σ)`. -/
theorem petzSupport_fixes_rank_deficient_witness :
    let σ : DensityState (Fin 2) :=
      DensityState.pure ![1, 0] (by simp [dotProduct, Fin.sum_univ_two])
    ¬ IsPosDef σ.mat ∧
    ∃ (σw : SpectralWitness σ.mat) (τw : SpectralWitness (ampDampHalfChannel.apply σ.mat)),
      (letI := σ.nonempty
       petzSupportChannel ampDampHalfChannel σw τw σ.psd
         (ampDampHalfChannel.apply_psd σ.psd)).apply (ampDampHalfChannel.apply σ.mat) = σ.mat := by
  intro σ
  have hNotPos : ¬ IsPosDef σ.mat := by
    intro hpd
    have hpos := hpd.2 ![0, 1] (fun h => by simpa using congrFun h 1)
    have hq : star ![0, (1 : ℂ)] ⬝ᵥ (σ.mat *ᵥ ![0, 1]) = 0 := by
      simp [σ, DensityState.pure, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hq] at hpos
    simp at hpos
  have hσ_mat : σ.mat = !![(1 : ℂ), 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [σ, DensityState.pure]
  have hτ_mat : ampDampHalfChannel.apply σ.mat = σ.mat := by
    rw [hσ_mat]
    ext i j
    simp only [KrausChannel.apply, Fintype.sum_bool, ampDampHalfChannel, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp
  let σw : SpectralWitness σ.mat :=
    { U := 1
      unitary := isUnitary_one
      eigs := fun i => if i = 0 then 1 else 0
      decomp := by
        rw [hσ_mat]
        ext i j
        fin_cases i <;> fin_cases j <;> simp }
  let τw : SpectralWitness (ampDampHalfChannel.apply σ.mat) :=
    { U := 1
      unitary := isUnitary_one
      eigs := fun i => if i = 0 then 1 else 0
      decomp := by
        rw [hτ_mat, hσ_mat]
        ext i j
        fin_cases i <;> fin_cases j <;> simp }
  exact ⟨hNotPos, σw, τw, petzSupport_fixes_reference ampDampHalfChannel σ σw τw⟩

/-- Explicit amplitude-damping irreversibility witness (`γ = 1/2`, `σ = I₂/2`, `ρ = |1⟩⟨1|`):
Petz recovery fails to recover `|1⟩⟨1|`, leaving exact trace distance `1/3 > 0`. -/
theorem petz_ampDamp_nonrecovery_witness :
    let σ : DensityState (Fin 2) := DensityState.maxMixed (Fin 2)
    let ρ : DensityState (Fin 2) :=
      DensityState.pure ![0, 1] (by simp [dotProduct, Fin.sum_univ_two])
    ∃ (σw : PosSpectralWitness σ.mat) (τw : PosSpectralWitness (ampDampHalfChannel.apply σ.mat)),
      (petzChannel ampDampHalfChannel σw τw).apply (ampDampHalfChannel.apply ρ.mat) ≠ ρ.mat ∧
      traceDist ((petzChannel ampDampHalfChannel σw τw).applyDensity
        (ampDampHalfChannel.applyDensity ρ)) ρ = (1 / 3 : ℝ) ∧
      0 < traceDist ((petzChannel ampDampHalfChannel σw τw).applyDensity
        (ampDampHalfChannel.applyDensity ρ)) ρ := by
  intro σ ρ
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h2sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by rw [sq, h2]
  have h2ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  have h2_4 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = 4 := by
    calc
      ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) ^ 2 := by ring
      _ = 2 ^ 2 := by rw [h2sq]
      _ = 4 := by norm_num
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h3sq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by rw [sq, h3]
  have h3ne : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  let σw : PosSpectralWitness σ.mat :=
    { U := 1
      unitary := isUnitary_one
      eigs := fun _ => (1 / 2 : ℝ)
      decomp := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [σ, DensityState.maxMixed]
      pos := fun _ => by norm_num }
  have hτ_mat : ampDampHalfChannel.apply σ.mat = !![(3 / 4 : ℂ), 0; 0, (1 / 4 : ℂ)] := by
    ext i j
    simp only [KrausChannel.apply, Fintype.sum_bool, ampDampHalfChannel, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, σ, DensityState.maxMixed]
    fin_cases i <;> fin_cases j <;> (simp; try (field_simp [h2ne]; simp [h2sq]; norm_num))
  let τw : PosSpectralWitness (ampDampHalfChannel.apply σ.mat) :=
    { U := 1
      unitary := isUnitary_one
      eigs := fun i => if i = 0 then (3 / 4 : ℝ) else (1 / 4 : ℝ)
      decomp := by
        rw [hτ_mat]
        ext i j
        fin_cases i <;> fin_cases j <;> (simp; try norm_num)
      pos := fun i => by fin_cases i <;> norm_num }
  have hRec : (petzChannel ampDampHalfChannel σw τw).apply (ampDampHalfChannel.apply ρ.mat) =
      !![(1 / 3 : ℂ), 0; 0, (2 / 3 : ℂ)] := by
    have hAppρ : ampDampHalfChannel.apply ρ.mat = !![(1 / 2 : ℂ), 0; 0, (1 / 2 : ℂ)] := by
      ext i j
      simp only [KrausChannel.apply, Fintype.sum_bool, ampDampHalfChannel, ρ, DensityState.pure,
        Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
        Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> (simp; try (field_simp [h2ne]; norm_num [h2sq]))
    have hσsqrt : σw.sqrt = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      simp only [PosSpectralWitness.sqrt, SpectralWitness.funcApply, σw, Matrix.one_mul,
        Matrix.conjTranspose_one, Matrix.mul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp
    have hτinv : τw.invSqrt = !![(2 / Real.sqrt 3 : ℂ), 0; 0, (2 : ℂ)] := by
      have hrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      ext i j
      simp only [PosSpectralWitness.invSqrt, SpectralWitness.funcApply, τw, Matrix.one_mul,
        Matrix.conjTranspose_one, Matrix.mul_one]
      fin_cases i <;> fin_cases j <;> (simp; try simp [hrt4])
    have hR0 : (petzChannel ampDampHalfChannel σw τw).kraus false =
        !![((Real.sqrt 2 / Real.sqrt 3 : ℝ) : ℂ), 0; 0, (1 : ℂ)] := by
      change σw.sqrt * (ampDampHalfChannel.K false)ᴴ * τw.invSqrt = _
      rw [hσsqrt, hτinv]
      ext i j
      simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, smul_eq_mul, KrausChannel.K, ampDampHalfChannel]
      fin_cases i <;> fin_cases j <;> (simp; try (field_simp [h2ne, h3ne]; norm_num [h2sq]))
    have hR1 : (petzChannel ampDampHalfChannel σw τw).kraus true =
        !![0, 0; ((1 / Real.sqrt 3 : ℝ) : ℂ), (0 : ℂ)] := by
      change σw.sqrt * (ampDampHalfChannel.K true)ᴴ * τw.invSqrt = _
      rw [hσsqrt, hτinv]
      ext i j
      simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, smul_eq_mul, KrausChannel.K, ampDampHalfChannel]
      fin_cases i <;> fin_cases j <;> (simp; try (field_simp [h2ne, h3ne]; norm_num [h2sq]))
    rw [KrausChannel.apply, Fintype.sum_bool, hAppρ, hR1, hR0]
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> (simp; try (field_simp [h2ne, h3ne]; norm_num [h2sq, h3sq]))
  have hDiff : (petzChannel ampDampHalfChannel σw τw).apply (ampDampHalfChannel.apply ρ.mat) - ρ.mat =
      !![(1 / 3 : ℂ), 0; 0, (-1 / 3 : ℂ)] := by
    rw [hRec]
    ext i j
    fin_cases i <;> fin_cases j <;> (simp [ρ, DensityState.pure]; try norm_num)
  have hNe : (petzChannel ampDampHalfChannel σw τw).apply (ampDampHalfChannel.apply ρ.mat) ≠ ρ.mat := by
    intro h
    have h00 := congrFun (congrFun hDiff 0) 0
    rw [h, sub_self] at h00
    norm_num at h00
  let wΔ : SpectralWitness
      (((petzChannel ampDampHalfChannel σw τw).applyDensity (ampDampHalfChannel.applyDensity ρ)).mat - ρ.mat) :=
    { U := 1
      unitary := isUnitary_one
      eigs := fun i => if i = 0 then (1 / 3 : ℝ) else (-1 / 3 : ℝ)
      decomp := by
        change (petzChannel ampDampHalfChannel σw τw).apply (ampDampHalfChannel.apply ρ.mat) - ρ.mat = _
        rw [hDiff]
        ext i j
        fin_cases i <;> fin_cases j <;> simp }
  have hTD : traceDist ((petzChannel ampDampHalfChannel σw τw).applyDensity
      (ampDampHalfChannel.applyDensity ρ)) ρ = (1 / 3 : ℝ) := by
    unfold traceDist
    rw [spectral_traceNormSplit wΔ, Fin.sum_univ_two]
    dsimp [wΔ]
    norm_num
  exact ⟨σw, τw, hNe, hTD, by rw [hTD]; norm_num⟩

/-! ## Section 2: Proposition 4B — Barnum–Knill Near-Optimal Entanglement Fidelity -/

/-- Entanglement fidelity `F_e(σ, Ψ) := ∑ r, ‖Tr(σ * Ψ_r)‖²` for a Kraus channel `Ψ`. -/
noncomputable def entanglementFidelity {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    (σ : Matrix m m ℂ) (Ψ : KrausChannel ι m m) : ℝ :=
  ∑ r : ι, ‖(σ * Ψ.K r).trace‖ ^ 2

theorem entanglementFidelity_nonneg {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    (σ : Matrix m m ℂ) (Ψ : KrausChannel ι m m) :
    0 ≤ entanglementFidelity σ Ψ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

noncomputable def bkAop {ι' m n : Type*} [Fintype ι'] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    {σmat : Matrix m m ℂ} (wσ : PosSpectralWitness σmat)
    {τmat : Matrix n n ℂ} (wτ : PosSpectralWitness τmat)
    (R : KrausChannel ι' n m) (j : ι') (p : m × n) : ℂ :=
  ((Real.sqrt (Real.sqrt (wσ.eigs p.1)) * Real.sqrt (Real.sqrt (wτ.eigs p.2)) : ℝ) : ℂ) *
    (wσ.Uᴴ * R.K j * wτ.U) p.1 p.2

noncomputable def bkBop {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    {σmat : Matrix m m ℂ} (wσ : PosSpectralWitness σmat)
    {τmat : Matrix n n ℂ} (wτ : PosSpectralWitness τmat)
    (Φ : KrausChannel ι m n) (k : ι) (p : m × n) : ℂ :=
  ((Real.sqrt (wσ.eigs p.1) * Real.sqrt (Real.sqrt (wσ.eigs p.1)) *
    (Real.sqrt (Real.sqrt (wτ.eigs p.2)))⁻¹ : ℝ) : ℂ) * (wτ.Uᴴ * Φ.K k * wσ.U) p.2 p.1

theorem bkZ_le_one {ι ι' m n : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) (R : KrausChannel ι' n m)
    (σ : DensityState m) (wσ : PosSpectralWitness σ.mat)
    (wτ : PosSpectralWitness (Φ.apply σ.mat)) :
    ∑ pq : (m × n) × (m × n),
        ‖∑ j : ι', bkAop wσ wτ R j pq.1 * star (bkAop wσ wτ R j pq.2)‖ ^ 2 ≤ 1 := by
  let s : m → ℝ := wσ.eigs
  let t : n → ℝ := wτ.eigs
  have hs_pos : ∀ a, 0 < s a := wσ.pos
  have ht_pos : ∀ b, 0 < t b := wτ.pos
  let α : m → ℝ := fun a => Real.sqrt (Real.sqrt (s a))
  let β : n → ℝ := fun b => Real.sqrt (Real.sqrt (t b))
  have hα_sq : ∀ a, α a * α a = Real.sqrt (s a) := fun a =>
    Real.mul_self_sqrt (le_of_lt (Real.sqrt_pos.mpr (hs_pos a)))
  have hβ_sq : ∀ b, β b * β b = Real.sqrt (t b) := fun b =>
    Real.mul_self_sqrt (le_of_lt (Real.sqrt_pos.mpr (ht_pos b)))
  let Ltilde : ι' → Matrix m n ℂ := fun j => wσ.Uᴴ * R.K j * wτ.U
  let W : m × ι' → m × ι' → ℂ := fun aj a'j' =>
    ∑ b : n, (Real.sqrt (t b) : ℂ) * Ltilde aj.2 aj.1 b * star (Ltilde a'j'.2 a'j'.1 b)
  have hZ_rewrite :
      ∑ pq : (m × n) × (m × n),
          ‖∑ j : ι', bkAop wσ wτ R j pq.1 * star (bkAop wσ wτ R j pq.2)‖ ^ 2 =
        ∑ jj' : ι' × ι', ‖∑ a : m, (Real.sqrt (s a) : ℂ) * W (a, jj'.1) (a, jj'.2)‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    rw [normSq_gram_eq (bkAop wσ wτ R)]
    rw [Fintype.sum_prod_type
      (f := fun jj' : ι' × ι' => ‖∑ a : m, (Real.sqrt (s a) : ℂ) * W (a, jj'.1) (a, jj'.2)‖ ^ 2)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ =>
      congrArg (· ^ 2) (congrArg norm ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [W, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [bkAop, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    have hsq_s : ((α a : ℂ) * (α a : ℂ)) = (Real.sqrt (s a) : ℂ) := by
      rw [← Complex.ofReal_mul, hα_sq a]
    have hsq_t : ((β b : ℂ) * (β b : ℂ)) = (Real.sqrt (t b) : ℂ) := by
      rw [← Complex.ofReal_mul, hβ_sq b]
    dsimp only [s, t, α, β, Ltilde] at hsq_s hsq_t ⊢
    calc
      ((Real.sqrt (Real.sqrt (wσ.eigs a)) : ℂ) * (Real.sqrt (Real.sqrt (wτ.eigs b)) : ℂ)) *
          (wσ.Uᴴ * R.K j * wτ.U) a b *
          ((Real.sqrt (Real.sqrt (wσ.eigs a)) : ℂ) * (Real.sqrt (Real.sqrt (wτ.eigs b)) : ℂ) *
            (starRingEnd ℂ) ((wσ.Uᴴ * R.K j' * wτ.U) a b))
          = ((Real.sqrt (Real.sqrt (wσ.eigs a)) : ℂ) * (Real.sqrt (Real.sqrt (wσ.eigs a)) : ℂ)) *
              (((Real.sqrt (Real.sqrt (wτ.eigs b)) : ℂ) * (Real.sqrt (Real.sqrt (wτ.eigs b)) : ℂ)) *
                (wσ.Uᴴ * R.K j * wτ.U) a b *
                (starRingEnd ℂ) ((wσ.Uᴴ * R.K j' * wτ.U) a b)) := by ring
      _ = (Real.sqrt (wσ.eigs a) : ℂ) * ((Real.sqrt (wτ.eigs b) : ℂ) *
            (wσ.Uᴴ * R.K j * wτ.U) a b * star ((wσ.Uᴴ * R.K j' * wτ.U) a b)) := by
          rw [hsq_s, hsq_t, Complex.star_def]
  have hCS_a : ∀ j j',
      ‖∑ a : m, (Real.sqrt (s a) : ℂ) * W (a, j) (a, j')‖ ^ 2 ≤
        (∑ a : m, s a) * (∑ a : m, ‖W (a, j) (a, j')‖ ^ 2) := fun j j' => by
    have h1 : ‖∑ a : m, (Real.sqrt (s a) : ℂ) * W (a, j) (a, j')‖ ≤
        ∑ a : m, Real.sqrt (s a) * ‖W (a, j) (a, j')‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine h2.trans ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun a _ => Real.sq_sqrt (le_of_lt (hs_pos a))
  have hs_sum : ∑ a : m, s a = 1 := by
    have htr := wσ.toSpectralWitness.trace_funcApply id
    rw [wσ.toSpectralWitness.funcApply_id, σ.trace_one] at htr
    have hre := congrArg Complex.re htr
    simpa [Complex.re_sum, s] using hre.symm
  have hW_sum : ∑ jj' : ι' × ι', ∑ a : m, ∑ a' : m, ‖W (a, jj'.1) (a', jj'.2)‖ ^ 2 = 1 := by
    let Yop : n → m × ι' → ℂ := fun b aj => (β b : ℂ) * Ltilde aj.2 aj.1 b
    have hW_eq : ∀ aj a'j' : m × ι', W aj a'j' = ∑ b : n, Yop b aj * star (Yop b a'j') :=
      fun aj a'j' => Finset.sum_congr rfl fun b _ => by
        simp only [Yop, Complex.star_def, map_mul, Complex.conj_ofReal]
        have hsq_t : ((β b : ℂ) * (β b : ℂ)) = (Real.sqrt (t b) : ℂ) := by
          rw [← Complex.ofReal_mul, hβ_sq b]
        calc
          (Real.sqrt (t b) : ℂ) * Ltilde aj.2 aj.1 b * (starRingEnd ℂ) (Ltilde a'j'.2 a'j'.1 b)
              = ((β b : ℂ) * (β b : ℂ)) * Ltilde aj.2 aj.1 b *
                  (starRingEnd ℂ) (Ltilde a'j'.2 a'j'.1 b) := by rw [hsq_t]
          _ = (β b : ℂ) * Ltilde aj.2 aj.1 b *
                ((β b : ℂ) * (starRingEnd ℂ) (Ltilde a'j'.2 a'j'.1 b)) := by ring
    have hL_tp : ∑ j : ι', (Ltilde j)ᴴ * Ltilde j = 1 := by
      calc
        ∑ j : ι', (wσ.Uᴴ * R.K j * wτ.U)ᴴ * (wσ.Uᴴ * R.K j * wτ.U)
            = ∑ j : ι', wτ.Uᴴ * ((R.K j)ᴴ * (wσ.U * wσ.Uᴴ) * R.K j) * wτ.U := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = wτ.Uᴴ * (∑ j : ι', (R.K j)ᴴ * R.K j) * wτ.U := by
          simp only [wσ.unitary.2, Matrix.mul_one, Matrix.mul_sum, Matrix.sum_mul]
        _ = 1 := by rw [R.tp, Matrix.mul_one, wτ.unitary.1]
    have hY_inner : ∀ b b' : n, ∑ aj : m × ι', Yop b aj * star (Yop b' aj) =
        if b = b' then (Real.sqrt (t b) : ℂ) else 0 := fun b b' => by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hsum_L : ∑ j : ι', ∑ a : m, Ltilde j a b * star (Ltilde j a b') =
          if b = b' then 1 else 0 := by
        have hEntry := congrFun (congrFun hL_tp b') b
        rw [Matrix.sum_apply] at hEntry
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hEntry
        have hcomm : ∑ j : ι', ∑ a : m, Ltilde j a b * star (Ltilde j a b') =
            ∑ j : ι', ∑ a : m, star (Ltilde j a b') * Ltilde j a b :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
        rw [hcomm, hEntry]
        by_cases hbb' : b = b'
        · subst hbb'; simp
        · simp [hbb', Matrix.one_apply_ne (Ne.symm hbb')]
      calc
        ∑ j : ι', ∑ a : m, Yop b (a, j) * star (Yop b' (a, j))
            = ((β b : ℂ) * (β b' : ℂ)) * ∑ j : ι', ∑ a : m, Ltilde j a b * star (Ltilde j a b') := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Yop, Complex.star_def, map_mul, Complex.conj_ofReal]
          ring
        _ = ((β b : ℂ) * (β b' : ℂ)) * (if b = b' then 1 else 0) := by rw [hsum_L]
        _ = if b = b' then (Real.sqrt (t b) : ℂ) else 0 := by
          by_cases hbb' : b = b'
          · subst hbb'
            simp only [↓reduceIte, mul_one]
            rw [← Complex.ofReal_mul, hβ_sq b]
          · simp [hbb']
    have hPerm : ∑ jj' : ι' × ι', ∑ a : m, ∑ a' : m, ‖W (a, jj'.1) (a', jj'.2)‖ ^ 2 =
        ∑ aj : m × ι', ∑ a'j' : m × ι', ‖W aj a'j'‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      rw [Fintype.sum_prod_type (f := fun aj : m × ι' => ∑ a'j' : m × ι', ‖W aj a'j'‖ ^ 2)]
      simp_rw [Fintype.sum_prod_type (f := fun a'j' : m × ι' => ‖W _ a'j'‖ ^ 2)]
      calc
        ∑ j : ι', ∑ j' : ι', ∑ a : m, ∑ a' : m, ‖W (a, j) (a', j')‖ ^ 2
            = ∑ j : ι', ∑ a : m, ∑ j' : ι', ∑ a' : m, ‖W (a, j) (a', j')‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ a : m, ∑ j : ι', ∑ j' : ι', ∑ a' : m, ‖W (a, j) (a', j')‖ ^ 2 :=
          Finset.sum_comm
        _ = ∑ a : m, ∑ j : ι', ∑ a' : m, ∑ j' : ι', ‖W (a, j) (a', j')‖ ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    rw [hPerm]
    simp_rw [hW_eq]
    rw [normSq_gram_eq Yop]
    simp_rw [hY_inner]
    have ht_sum : ∑ b : n, t b = 1 := by
      have htr := wτ.toSpectralWitness.trace_funcApply id
      rw [wτ.toSpectralWitness.funcApply_id, Φ.apply_trace, σ.trace_one] at htr
      have hre := congrArg Complex.re htr
      simpa [Complex.re_sum, t] using hre.symm
    calc
      ∑ b : n, ∑ b' : n, ‖if b = b' then (Real.sqrt (t b) : ℂ) else 0‖ ^ 2
          = ∑ b : n, ‖(Real.sqrt (t b) : ℂ)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hne; simp [hne.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      _ = ∑ b : n, t b := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (le_of_lt (ht_pos b))]
      _ = 1 := ht_sum
  rw [hZ_rewrite]
  calc
    ∑ jj' : ι' × ι', ‖∑ a : m, (Real.sqrt (s a) : ℂ) * W (a, jj'.1) (a, jj'.2)‖ ^ 2
        ≤ ∑ jj' : ι' × ι', ∑ a : m, ‖W (a, jj'.1) (a, jj'.2)‖ ^ 2 := by
      refine Finset.sum_le_sum fun jj' _ => ?_
      simpa [hs_sum] using hCS_a jj'.1 jj'.2
    _ ≤ ∑ jj' : ι' × ι', ∑ a : m, ∑ a' : m, ‖W (a, jj'.1) (a', jj'.2)‖ ^ 2 := by
      refine Finset.sum_le_sum fun jj' _ => Finset.sum_le_sum fun a _ =>
        Finset.single_le_sum (f := fun a' : m => ‖W (a, jj'.1) (a', jj'.2)‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    _ = 1 := hW_sum

theorem sum4_swap_prod {ι' ι P : Type*} [Fintype ι'] [Fintype ι] [Fintype P]
    (f : ι' → ι → P → P → ℂ) :
    ∑ j : ι', ∑ k : ι, ∑ p : P, ∑ q : P, f j k p q =
      ∑ p : P, ∑ q : P, ∑ j : ι', ∑ k : ι, f j k p q := by
  calc
    ∑ j : ι', ∑ k : ι, ∑ p : P, ∑ q : P, f j k p q
        = ∑ j : ι', ∑ p : P, ∑ k : ι, ∑ q : P, f j k p q := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ p : P, ∑ j : ι', ∑ k : ι, ∑ q : P, f j k p q := Finset.sum_comm
    _ = ∑ p : P, ∑ j : ι', ∑ q : P, ∑ k : ι, f j k p q := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ p : P, ∑ q : P, ∑ j : ι', ∑ k : ι, f j k p q := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_comm

theorem bkPetzTrace_eq {ι m n : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) (σ : DensityState m) (wσ : PosSpectralWitness σ.mat)
    (wτ : PosSpectralWitness (Φ.apply σ.mat)) (k₁ k₂ : ι) :
    (σ.mat * ((petzChannel Φ wσ wτ).comp Φ).K (k₂, k₁)).trace =
      ∑ p : m × n, bkBop wσ wτ Φ k₁ p * star (bkBop wσ wτ Φ k₂ p) := by
  let s : m → ℝ := wσ.eigs
  let t : n → ℝ := wτ.eigs
  have hs_pos : ∀ a, 0 < s a := wσ.pos
  have ht_pos : ∀ b, 0 < t b := wτ.pos
  let α : m → ℝ := fun a => Real.sqrt (Real.sqrt (s a))
  let β : n → ℝ := fun b => Real.sqrt (Real.sqrt (t b))
  have hα_sq : ∀ a, α a * α a = Real.sqrt (s a) := fun a =>
    Real.mul_self_sqrt (le_of_lt (Real.sqrt_pos.mpr (hs_pos a)))
  have hβ_sq : ∀ b, β b * β b = Real.sqrt (t b) := fun b =>
    Real.mul_self_sqrt (le_of_lt (Real.sqrt_pos.mpr (ht_pos b)))
  let Ktilde : ι → Matrix n m ℂ := fun k => wτ.Uᴴ * Φ.K k * wσ.U
  have hMat : σ.mat * ((petzChannel Φ wσ wτ).comp Φ).K (k₂, k₁) =
      wσ.U * Matrix.diagonal (fun a => ((s a * Real.sqrt (s a) : ℝ) : ℂ)) * (Ktilde k₂)ᴴ *
        Matrix.diagonal (fun b => ((Real.sqrt (t b))⁻¹ : ℂ)) * Ktilde k₁ * wσ.Uᴴ := by
    have hcompK : ((petzChannel Φ wσ wτ).comp Φ).K (k₂, k₁) =
        wσ.sqrt * (Φ.K k₂)ᴴ * wτ.invSqrt * Φ.K k₁ := rfl
    have hσ32 : σ.mat * wσ.sqrt =
        wσ.U * Matrix.diagonal (fun a => ((s a * Real.sqrt (s a) : ℝ) : ℂ)) * wσ.Uᴴ := by
      calc
        σ.mat * wσ.sqrt = wσ.toSpectralWitness.funcApply id * wσ.toSpectralWitness.funcApply Real.sqrt := by
          rw [wσ.toSpectralWitness.funcApply_id]; rfl
        _ = wσ.toSpectralWitness.funcApply (fun x => id x * Real.sqrt x) :=
          wσ.toSpectralWitness.funcApply_mul _ _
        _ = wσ.U * Matrix.diagonal (fun a => ((s a * Real.sqrt (s a) : ℝ) : ℂ)) * wσ.Uᴴ := rfl
    have hτinvDef : wτ.invSqrt =
        wτ.U * Matrix.diagonal (fun b => ((Real.sqrt (t b))⁻¹ : ℂ)) * wτ.Uᴴ := by
      simp [PosSpectralWitness.invSqrt, SpectralWitness.funcApply, t, Complex.ofReal_inv]
    rw [hcompK]
    calc
      σ.mat * (wσ.sqrt * (Φ.K k₂)ᴴ * wτ.invSqrt * Φ.K k₁)
          = (σ.mat * wσ.sqrt) * (Φ.K k₂)ᴴ * wτ.invSqrt * Φ.K k₁ := by
        simp only [Matrix.mul_assoc]
      _ = wσ.U * Matrix.diagonal (fun a => ((s a * Real.sqrt (s a) : ℝ) : ℂ)) *
            (wσ.Uᴴ * (Φ.K k₂)ᴴ * (wτ.U * wτ.Uᴴ)) *
            (wτ.U * Matrix.diagonal (fun b => ((Real.sqrt (t b))⁻¹ : ℂ)) * wτ.Uᴴ) *
            Φ.K k₁ * (wσ.U * wσ.Uᴴ) := by
        rw [hσ32, hτinvDef, wτ.unitary.2, wσ.unitary.2, Matrix.mul_one, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = wσ.U * Matrix.diagonal (fun a => ((s a * Real.sqrt (s a) : ℝ) : ℂ)) * (Ktilde k₂)ᴴ *
            Matrix.diagonal (fun b => ((Real.sqrt (t b))⁻¹ : ℂ)) * Ktilde k₁ * wσ.Uᴴ := by
        simp only [Ktilde, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc wτ.Uᴴ wτ.U, wτ.unitary.1, Matrix.one_mul]
  calc
    (σ.mat * ((petzChannel Φ wσ wτ).comp Φ).K (k₂, k₁)).trace
        = (wσ.U * (Matrix.diagonal (fun a => ((s a * Real.sqrt (s a) : ℝ) : ℂ)) * (Ktilde k₂)ᴴ *
            Matrix.diagonal (fun b => ((Real.sqrt (t b))⁻¹ : ℂ)) * Ktilde k₁ * wσ.Uᴴ)).trace := by
      rw [hMat]; simp only [Matrix.mul_assoc]
    _ = (Matrix.diagonal (fun a => ((s a * Real.sqrt (s a) : ℝ) : ℂ)) * (Ktilde k₂)ᴴ *
            Matrix.diagonal (fun b => ((Real.sqrt (t b))⁻¹ : ℂ)) * Ktilde k₁ * (wσ.Uᴴ * wσ.U)).trace := by
      rw [Matrix.trace_mul_comm wσ.U]; simp only [Matrix.mul_assoc]
    _ = (Matrix.diagonal (fun a => ((s a * Real.sqrt (s a) : ℝ) : ℂ)) *
            ((Ktilde k₂)ᴴ * Matrix.diagonal (fun b => ((Real.sqrt (t b))⁻¹ : ℂ)) * Ktilde k₁)).trace := by
      rw [wσ.unitary.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = ∑ a : m, ∑ b : n,
          ((s a * Real.sqrt (s a) : ℝ) : ℂ) * star (Ktilde k₂ b a) *
            ((Real.sqrt (t b))⁻¹ : ℂ) * Ktilde k₁ b a := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
        mul_ite, mul_zero, Matrix.conjTranspose_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte]; ring
        · intro x _ hxne; exact if_neg hxne
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro x _ hxne; exact if_neg hxne.symm
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    _ = ∑ p : m × n, bkBop wσ wτ Φ k₁ p * star (bkBop wσ wτ Φ k₂ p) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [bkBop, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal,
        Complex.ofReal_mul, Complex.ofReal_inv]
      have hs_eq : (Real.sqrt (s a) : ℂ) * (α a : ℂ) * ((Real.sqrt (s a) : ℂ) * (α a : ℂ)) =
          (s a : ℂ) * (Real.sqrt (s a) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        calc
          Real.sqrt (s a) * α a * (Real.sqrt (s a) * α a)
              = (Real.sqrt (s a) * Real.sqrt (s a)) * (α a * α a) := by ring
          _ = s a * Real.sqrt (s a) := by
            rw [Real.mul_self_sqrt (le_of_lt (hs_pos a)), hα_sq a]
      have ht_eq : ((β b : ℂ)⁻¹ * (β b : ℂ)⁻¹) = ((Real.sqrt (t b))⁻¹ : ℂ) := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, hβ_sq b, Complex.ofReal_inv]
      dsimp only [s, t, α, β, Ktilde] at hs_eq ht_eq ⊢
      calc
        (wσ.eigs a : ℂ) * (Real.sqrt (wσ.eigs a) : ℂ) *
            (starRingEnd ℂ) ((wτ.Uᴴ * Φ.K k₂ * wσ.U) b a) *
            ((Real.sqrt (wτ.eigs b))⁻¹ : ℂ) * (wτ.Uᴴ * Φ.K k₁ * wσ.U) b a
            = ((Real.sqrt (wσ.eigs a) : ℂ) * (Real.sqrt (Real.sqrt (wσ.eigs a)) : ℂ) *
                ((Real.sqrt (wσ.eigs a) : ℂ) * (Real.sqrt (Real.sqrt (wσ.eigs a)) : ℂ))) *
                (starRingEnd ℂ) ((wτ.Uᴴ * Φ.K k₂ * wσ.U) b a) *
                ((Real.sqrt (Real.sqrt (wτ.eigs b)) : ℂ)⁻¹ *
                  (Real.sqrt (Real.sqrt (wτ.eigs b)) : ℂ)⁻¹) *
                (wτ.Uᴴ * Φ.K k₁ * wσ.U) b a := by
          rw [hs_eq, ht_eq]
        _ = ((Real.sqrt (wσ.eigs a) : ℂ) * (Real.sqrt (Real.sqrt (wσ.eigs a)) : ℂ) *
                (Real.sqrt (Real.sqrt (wτ.eigs b)) : ℂ)⁻¹) *
                (wτ.Uᴴ * Φ.K k₁ * wσ.U) b a *
              ((Real.sqrt (wσ.eigs a) : ℂ) * (Real.sqrt (Real.sqrt (wσ.eigs a)) : ℂ) *
                (Real.sqrt (Real.sqrt (wτ.eigs b)) : ℂ)⁻¹ *
                (starRingEnd ℂ) ((wτ.Uᴴ * Φ.K k₂ * wσ.U) b a)) := by
          ring

theorem bkX_eq {ι m n : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) (σ : DensityState m) (wσ : PosSpectralWitness σ.mat)
    (wτ : PosSpectralWitness (Φ.apply σ.mat)) :
    ∑ pq : (m × n) × (m × n),
        ‖∑ k : ι, bkBop wσ wτ Φ k pq.1 * star (bkBop wσ wτ Φ k pq.2)‖ ^ 2 =
      entanglementFidelity σ.mat ((petzChannel Φ wσ wτ).comp Φ) := by
  have hNorm := normSq_gram_eq (bkBop wσ wτ Φ)
  rw [Fintype.sum_prod_type, hNorm]
  unfold entanglementFidelity
  conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  rw [bkPetzTrace_eq Φ σ wσ wτ k₁ k₂]

/-- **Barnum–Knill Near-Optimal Entanglement Fidelity (`barnum_knill_petz_bound`):**
For every competitor CPTP recovery `R : KrausChannel ι' n m`,
`(F_e(σ, R ∘ Φ))² ≤ F_e(σ, R_{σ,Φ} ∘ Φ)`. -/
theorem barnum_knill_petz_bound {ι ι' m n : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) (R : KrausChannel ι' n m)
    (σ : DensityState m) (wσ : PosSpectralWitness σ.mat)
    (wτ : PosSpectralWitness (Φ.apply σ.mat)) :
    (entanglementFidelity σ.mat (R.comp Φ)) ^ 2 ≤
      entanglementFidelity σ.mat ((petzChannel Φ wσ wτ).comp Φ) := by
  let s : m → ℝ := wσ.eigs
  let t : n → ℝ := wτ.eigs
  have hs_pos : ∀ a, 0 < s a := wσ.pos
  have ht_pos : ∀ b, 0 < t b := wτ.pos
  let α : m → ℝ := fun a => Real.sqrt (Real.sqrt (s a))
  let β : n → ℝ := fun b => Real.sqrt (Real.sqrt (t b))
  have hβ_pos : ∀ b, 0 < β b := fun b => Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (ht_pos b))
  have hα_sq : ∀ a, α a * α a = Real.sqrt (s a) := fun a =>
    Real.mul_self_sqrt (le_of_lt (Real.sqrt_pos.mpr (hs_pos a)))
  have hs_factor : ∀ a, α a * (Real.sqrt (s a) * α a) = s a := fun a => by
    calc
      α a * (Real.sqrt (s a) * α a) = (α a * α a) * Real.sqrt (s a) := by ring
      _ = Real.sqrt (s a) * Real.sqrt (s a) := by rw [hα_sq a]
      _ = s a := Real.mul_self_sqrt (le_of_lt (hs_pos a))
  let Ltilde : ι' → Matrix m n ℂ := fun j => wσ.Uᴴ * R.K j * wτ.U
  let Ktilde : ι → Matrix n m ℂ := fun k => wτ.Uᴴ * Φ.K k * wσ.U
  let Z : m × n → m × n → ℂ := fun p q => ∑ j : ι', bkAop wσ wτ R j p * star (bkAop wσ wτ R j q)
  let X : m × n → m × n → ℂ := fun p q => ∑ k : ι, bkBop wσ wτ Φ k p * star (bkBop wσ wτ Φ k q)
  have hM_eq : ∀ j k, (σ.mat * (R.comp Φ).K (j, k)).trace =
      ∑ p : m × n, bkAop wσ wτ R j p * bkBop wσ wτ Φ k p := by
    intro j k
    have htr : (σ.mat * (R.K j * Φ.K k)).trace =
        (Matrix.diagonal (fun a => (s a : ℂ)) * Ltilde j * Ktilde k).trace := by
      calc
        (σ.mat * (R.K j * Φ.K k)).trace
            = ((wσ.U * Matrix.diagonal (fun a => (s a : ℂ)) * wσ.Uᴴ) * (R.K j * Φ.K k)).trace := by
          conv_lhs => rw [wσ.decomp]
        _ = (wσ.U * (Matrix.diagonal (fun a => (s a : ℂ)) * wσ.Uᴴ * (R.K j * Φ.K k))).trace := by
          simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun a => (s a : ℂ)) * wσ.Uᴴ * (R.K j * Φ.K k) * wσ.U).trace :=
          Matrix.trace_mul_comm wσ.U _
        _ = (Matrix.diagonal (fun a => (s a : ℂ)) *
              (wσ.Uᴴ * R.K j * (wτ.U * wτ.Uᴴ) * Φ.K k * wσ.U)).trace := by
          rw [wτ.unitary.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun a => (s a : ℂ)) * Ltilde j * Ktilde k).trace := by
          simp only [Ltilde, Ktilde, Matrix.mul_assoc]
    change (σ.mat * (R.K j * Φ.K k)).trace = _
    rw [htr, Matrix.trace, Fintype.sum_prod_type]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [bkAop, bkBop, Complex.ofReal_mul, Complex.ofReal_inv]
      have hβne : (β b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hβ_pos b))
      have hαs : ((α a : ℂ) * (Real.sqrt (s a) : ℂ) * (α a : ℂ)) = (s a : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        linear_combination hs_factor a
      dsimp only [s, t, α, β, Ltilde, Ktilde] at hβne hαs ⊢
      calc
        (wσ.eigs a : ℂ) * (wσ.Uᴴ * R.K j * wτ.U) a b * (wτ.Uᴴ * Φ.K k * wσ.U) b a
            = ((Real.sqrt (Real.sqrt (wσ.eigs a)) : ℂ) * (Real.sqrt (wσ.eigs a) : ℂ) *
                (Real.sqrt (Real.sqrt (wσ.eigs a)) : ℂ)) *
                (wσ.Uᴴ * R.K j * wτ.U) a b * (wτ.Uᴴ * Φ.K k * wσ.U) b a := by
          rw [hαs]
        _ = (Real.sqrt (Real.sqrt (wσ.eigs a)) : ℂ) * (Real.sqrt (Real.sqrt (wτ.eigs b)) : ℂ) *
              (wσ.Uᴴ * R.K j * wτ.U) a b *
              ((Real.sqrt (wσ.eigs a) : ℂ) * (Real.sqrt (Real.sqrt (wσ.eigs a)) : ℂ) *
                (Real.sqrt (Real.sqrt (wτ.eigs b)) : ℂ)⁻¹ * (wτ.Uᴴ * Φ.K k * wσ.U) b a) := by
          field_simp [hβne]
    · intro x _ hxne; exact Finset.sum_eq_zero fun b _ => if_neg hxne.symm
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hFe_eq : entanglementFidelity σ.mat (R.comp Φ) =
      (∑ pq : (m × n) × (m × n), Z pq.1 pq.2 * X pq.1 pq.2).re := by
    unfold entanglementFidelity
    rw [Fintype.sum_prod_type]
    have hterm : ∀ j k, ‖(σ.mat * (R.comp Φ).K (j, k)).trace‖ ^ 2 =
        ((∑ p : m × n, bkAop wσ wτ R j p * bkBop wσ wτ Φ k p) *
          star (∑ q : m × n, bkAop wσ wτ R j q * bkBop wσ wτ Φ k q)).re := fun j k => by
      rw [hM_eq j k, complex_norm_sq_eq_mul_conj_re]
    simp only [hterm, star_sum, star_mul', ← Complex.re_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Fintype.sum_prod_type]
    calc
      ∑ j : ι', ∑ k : ι, ∑ p : m × n, ∑ q : m × n,
          bkAop wσ wτ R j p * bkBop wσ wτ Φ k p *
            (star (bkAop wσ wτ R j q) * star (bkBop wσ wτ Φ k q))
          = ∑ p : m × n, ∑ q : m × n, ∑ j : ι', ∑ k : ι,
              bkAop wσ wτ R j p * bkBop wσ wτ Φ k p *
                (star (bkAop wσ wτ R j q) * star (bkBop wσ wτ Φ k q)) :=
        sum4_swap_prod _
      _ = ∑ p : m × n, ∑ q : m × n, Z p q * X p q := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        dsimp only [Z, X]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
  have hFe_le : entanglementFidelity σ.mat (R.comp Φ) ≤
      ∑ pq : (m × n) × (m × n), ‖Z pq.1 pq.2‖ * ‖X pq.1 pq.2‖ := by
    rw [hFe_eq]
    calc
      (∑ pq : (m × n) × (m × n), Z pq.1 pq.2 * X pq.1 pq.2).re
          ≤ ‖∑ pq : (m × n) × (m × n), Z pq.1 pq.2 * X pq.1 pq.2‖ := Complex.re_le_norm _
      _ ≤ ∑ pq : (m × n) × (m × n), ‖Z pq.1 pq.2 * X pq.1 pq.2‖ := norm_sum_le _ _
      _ = ∑ pq : (m × n) × (m × n), ‖Z pq.1 pq.2‖ * ‖X pq.1 pq.2‖ := by
        refine Finset.sum_congr rfl fun pq _ => norm_mul _ _
  have hCS : (entanglementFidelity σ.mat (R.comp Φ)) ^ 2 ≤
      (∑ pq : (m × n) × (m × n), ‖Z pq.1 pq.2‖ ^ 2) *
        (∑ pq : (m × n) × (m × n), ‖X pq.1 pq.2‖ ^ 2) := by
    have hsq : (entanglementFidelity σ.mat (R.comp Φ)) ^ 2 ≤
        (∑ pq : (m × n) × (m × n), ‖Z pq.1 pq.2‖ * ‖X pq.1 pq.2‖) ^ 2 :=
      pow_le_pow_left₀ (entanglementFidelity_nonneg σ.mat (R.comp Φ)) hFe_le 2
    exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
  have hZ_bound : ∑ pq : (m × n) × (m × n), ‖Z pq.1 pq.2‖ ^ 2 ≤ 1 :=
    bkZ_le_one Φ R σ wσ wτ
  have hX_eq : ∑ pq : (m × n) × (m × n), ‖X pq.1 pq.2‖ ^ 2 =
      entanglementFidelity σ.mat ((petzChannel Φ wσ wτ).comp Φ) :=
    bkX_eq Φ σ wσ wτ
  calc
    (entanglementFidelity σ.mat (R.comp Φ)) ^ 2
        ≤ (∑ pq : (m × n) × (m × n), ‖Z pq.1 pq.2‖ ^ 2) *
            (∑ pq : (m × n) × (m × n), ‖X pq.1 pq.2‖ ^ 2) := hCS
    _ ≤ 1 * (∑ pq : (m × n) × (m × n), ‖X pq.1 pq.2‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hZ_bound (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = entanglementFidelity σ.mat ((petzChannel Φ wσ wτ).comp Φ) := by rw [one_mul, hX_eq]

/-- Bit-flip channel at probability `p = 1/4` on `Fin 2`. -/
noncomputable def bitFlipQuarterChannel : KrausChannel Bool (Fin 2) (Fin 2) where
  kraus b :=
    if b then !![0, (1 / 2 : ℂ); (1 / 2 : ℂ), 0]
    else !![(Real.sqrt 3 / 2 : ℂ), 0; 0, (Real.sqrt 3 / 2 : ℂ)]
  tp := by
    have h3 : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    ext i j
    simp only [Fintype.sum_bool, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> (simp; try (rw [div_mul_div_comm, h3]; norm_num))

/-- Strict suboptimality witness for Barnum–Knill on `bitFlipQuarterChannel` (`p = 1/4`) at `σ = I₂/2`:
`F_e(σ, R_{σ,Φ} ∘ Φ) = 5/8 < 3/4 = F_e(σ, id ∘ Φ)` while `(3/4)^2 = 9/16 ≤ 5/8`. -/
theorem barnum_knill_strict_suboptimality_witness :
    let σ : DensityState (Fin 2) := DensityState.maxMixed (Fin 2)
    ∃ (σw : PosSpectralWitness σ.mat)
      (τw : PosSpectralWitness (bitFlipQuarterChannel.apply σ.mat)),
      entanglementFidelity σ.mat ((petzChannel bitFlipQuarterChannel σw τw).comp bitFlipQuarterChannel) =
        (5 / 8 : ℝ) ∧
      entanglementFidelity σ.mat ((KrausChannel.id (Fin 2)).comp bitFlipQuarterChannel) =
        (3 / 4 : ℝ) ∧
      entanglementFidelity σ.mat ((petzChannel bitFlipQuarterChannel σw τw).comp bitFlipQuarterChannel) <
        entanglementFidelity σ.mat ((KrausChannel.id (Fin 2)).comp bitFlipQuarterChannel) ∧
      (entanglementFidelity σ.mat ((KrausChannel.id (Fin 2)).comp bitFlipQuarterChannel)) ^ 2 ≤
        entanglementFidelity σ.mat ((petzChannel bitFlipQuarterChannel σw τw).comp bitFlipQuarterChannel) := by
  intro σ
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h3sq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by rw [sq, h3]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h2ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  let σw : PosSpectralWitness σ.mat :=
    { U := 1
      unitary := isUnitary_one
      eigs := fun _ => (1 / 2 : ℝ)
      decomp := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [σ, DensityState.maxMixed]
      pos := fun _ => by norm_num }
  have hτ_eq : bitFlipQuarterChannel.apply σ.mat = σ.mat := by
    ext i j
    simp only [KrausChannel.apply, Fintype.sum_bool, bitFlipQuarterChannel, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, σ, DensityState.maxMixed]
    fin_cases i <;> fin_cases j <;> (simp; try (rw [mul_right_comm ((Real.sqrt 3 : ℝ) / 2 : ℂ), div_mul_div_comm, h3]; norm_num))
  let τw : PosSpectralWitness (bitFlipQuarterChannel.apply σ.mat) :=
    { U := 1
      unitary := isUnitary_one
      eigs := fun _ => (1 / 2 : ℝ)
      decomp := by
        rw [hτ_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [σ, DensityState.maxMixed]
      pos := fun _ => by norm_num }
  have hσsqrt : σw.sqrt = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    simp only [PosSpectralWitness.sqrt, SpectralWitness.funcApply, σw, Matrix.one_mul,
      Matrix.conjTranspose_one, Matrix.mul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp
  have hτinv : τw.invSqrt = ((Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    simp only [PosSpectralWitness.invSqrt, SpectralWitness.funcApply, τw, Matrix.one_mul,
      Matrix.conjTranspose_one, Matrix.mul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp
  have hPetzK : ∀ b, (petzChannel bitFlipQuarterChannel σw τw).K b = bitFlipQuarterChannel.K b := fun b => by
    change σw.sqrt * (bitFlipQuarterChannel.K b)ᴴ * τw.invSqrt = bitFlipQuarterChannel.K b
    rw [hσsqrt, hτinv]
    ext i j
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_apply,
      Matrix.conjTranspose_apply, smul_eq_mul, KrausChannel.K, bitFlipQuarterChannel]
    cases b <;> fin_cases i <;> fin_cases j <;> (simp; try field_simp [h2ne])
  have hFe_petz : entanglementFidelity σ.mat ((petzChannel bitFlipQuarterChannel σw τw).comp bitFlipQuarterChannel) =
      (5 / 8 : ℝ) := by
    unfold entanglementFidelity
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    have hK_eq : ∀ b₁ b₂, ((petzChannel bitFlipQuarterChannel σw τw).comp bitFlipQuarterChannel).K (b₁, b₂) =
        bitFlipQuarterChannel.K b₁ * bitFlipQuarterChannel.K b₂ := fun b₁ b₂ => by
      change (petzChannel bitFlipQuarterChannel σw τw).K b₁ * bitFlipQuarterChannel.K b₂ = _
      rw [hPetzK b₁]
    rw [hK_eq true true, hK_eq true false, hK_eq false true, hK_eq false false]
    have hTT : (σ.mat * (bitFlipQuarterChannel.K true * bitFlipQuarterChannel.K true)).trace = (1 / 4 : ℂ) := by
      simp only [σ, DensityState.maxMixed, KrausChannel.K, bitFlipQuarterChannel, if_true,
        Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      norm_num
    have hTF : (σ.mat * (bitFlipQuarterChannel.K true * bitFlipQuarterChannel.K false)).trace = 0 := by
      simp only [σ, DensityState.maxMixed, KrausChannel.K, bitFlipQuarterChannel, if_true,
        Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      norm_num
    have hFT : (σ.mat * (bitFlipQuarterChannel.K false * bitFlipQuarterChannel.K true)).trace = 0 := by
      simp only [σ, DensityState.maxMixed, KrausChannel.K, bitFlipQuarterChannel, if_true,
        Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      norm_num
    have hKf : bitFlipQuarterChannel.K false =
        ((Real.sqrt 3 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [KrausChannel.K, bitFlipQuarterChannel]
    have hFF : (σ.mat * (bitFlipQuarterChannel.K false * bitFlipQuarterChannel.K false)).trace = (3 / 4 : ℂ) := by
      rw [hKf, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_smul, Matrix.trace_smul, σ.trace_one]
      simp only [smul_eq_mul, mul_one, Complex.ofReal_div]
      norm_num
      linear_combination (1 / 4 : ℂ) * h3sq
    rw [hTT, hTF, hFT, hFF]
    norm_num
  have hFe_id : entanglementFidelity σ.mat ((KrausChannel.id (Fin 2)).comp bitFlipQuarterChannel) =
      (3 / 4 : ℝ) := by
    unfold entanglementFidelity
    rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool]
    have hT : (σ.mat * ((KrausChannel.id (Fin 2)).comp bitFlipQuarterChannel).K ((), true)).trace = 0 := by
      simp only [KrausChannel.comp, KrausChannel.id, KrausChannel.K, σ, DensityState.maxMixed,
        bitFlipQuarterChannel, Matrix.one_mul, if_true, Matrix.trace, Matrix.diag_apply,
        Fin.sum_univ_two, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      norm_num
    have hF : (σ.mat * ((KrausChannel.id (Fin 2)).comp bitFlipQuarterChannel).K ((), false)).trace =
        (Real.sqrt 3 / 2 : ℂ) := by
      have hK0 : ((KrausChannel.id (Fin 2)).comp bitFlipQuarterChannel).K ((), false) =
          ((Real.sqrt 3 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        change (1 : Matrix (Fin 2) (Fin 2) ℂ) * bitFlipQuarterChannel.K false = _
        rw [Matrix.one_mul]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [KrausChannel.K, bitFlipQuarterChannel]
      rw [hK0, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, σ.trace_one, smul_eq_mul, mul_one,
        Complex.ofReal_div]
      norm_num
    rw [hT, hF]
    have hsq3 : (Real.sqrt 3 / 2) ^ 2 = (3 / 4 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hnorm3 : ‖((Real.sqrt 3 : ℂ) / 2)‖ ^ 2 = (3 / 4 : ℝ) := by
      rw [show ((Real.sqrt 3 : ℂ) / 2) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) by
        simp [Complex.ofReal_div]]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), hsq3]
    rw [hnorm3]
    norm_num
  refine ⟨σw, τw, hFe_petz, hFe_id, ?_, ?_⟩
  · rw [hFe_petz, hFe_id]; norm_num
  · rw [hFe_petz, hFe_id]; norm_num

noncomputable def bkSupportAop {ι' m n : Type*} [Fintype ι'] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    {σmat : Matrix m m ℂ} (wσ : SpectralWitness σmat)
    {τmat : Matrix n n ℂ} (wτ : SpectralWitness τmat)
    (R : KrausChannel ι' n m) (j : ι') (p : m × n) : ℂ :=
  (if 0 < wσ.eigs p.1 * wτ.eigs p.2 then
    ((Real.sqrt (Real.sqrt (wσ.eigs p.1)) * Real.sqrt (Real.sqrt (wτ.eigs p.2)) : ℝ) : ℂ)
   else 0) * (wσ.Uᴴ * R.K j * wτ.U) p.1 p.2

noncomputable def bkSupportBop {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    {σmat : Matrix m m ℂ} (wσ : SpectralWitness σmat)
    {τmat : Matrix n n ℂ} (wτ : SpectralWitness τmat)
    (Φ : KrausChannel ι m n) (k : ι) (p : m × n) : ℂ :=
  (if 0 < wσ.eigs p.1 * wτ.eigs p.2 then
    ((Real.sqrt (wσ.eigs p.1) * Real.sqrt (Real.sqrt (wσ.eigs p.1)) *
      (Real.sqrt (Real.sqrt (wτ.eigs p.2)))⁻¹ : ℝ) : ℂ)
   else 0) * (wτ.Uᴴ * Φ.K k * wσ.U) p.2 p.1

theorem one_sub_supportProj_kraus_mul_self_eq_zero {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) {σmat : Matrix m m ℂ}
    (hσ : IsPosSemidef σmat) (wσ : SpectralWitness σmat)
    (wτ : SpectralWitness (Φ.apply σmat)) (k : ι) :
    (1 - supportProj wτ) * Φ.K k * σmat = 0 := by
  let Q : Matrix n n ℂ := 1 - supportProj wτ
  have hQh : Qᴴ = Q := (one_sub_supportProj_isHermitian wτ).eq
  have hτ : IsPosSemidef (Φ.apply σmat) := Φ.apply_psd hσ
  have hQτQ : Q * Φ.apply σmat * Q = 0 := by
    rw [one_sub_supportProj_mul_self wτ hτ, Matrix.zero_mul]
  let M : ι → Matrix n n ℂ := fun r =>
    (Q * Φ.K r * sqrtPos wσ) * (Q * Φ.K r * sqrtPos wσ)ᴴ
  have hM_sum : ∑ r : ι, M r = 0 := by
    calc
      ∑ r : ι, M r = ∑ r : ι, Q * (Φ.K r * (sqrtPos wσ * sqrtPos wσ) * (Φ.K r)ᴴ) * Q := by
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [M, Matrix.conjTranspose_mul, (sqrtPos_isHermitian wσ).eq, hQh, Matrix.mul_assoc]
      _ = Q * (∑ r : ι, Φ.K r * σmat * (Φ.K r)ᴴ) * Q := by
        simp only [sqrtPos_sq wσ hσ, Matrix.mul_sum, Matrix.sum_mul]
      _ = Q * Φ.apply σmat * Q := rfl
      _ = 0 := hQτQ
  have hM_tr : ∑ r : ι, (M r).trace.re = 0 := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, hM_sum, Matrix.trace_zero, Complex.zero_re]
  have hk_tr : (M k).trace.re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
      (IsPosSemidef.gram_left (Q * Φ.K r * sqrtPos wσ)).trace_nonneg).mp hM_tr k (Finset.mem_univ k)
  have hk_zero : M k = 0 :=
    ((IsPosSemidef.gram_left (Q * Φ.K k * sqrtPos wσ)).trace_eq_zero_iff).mp hk_tr
  have hQKs : Q * Φ.K k * sqrtPos wσ = 0 :=
    eq_zero_of_mul_conjTranspose_eq_zero hk_zero
  calc
    Q * Φ.K k * σmat = Q * Φ.K k * (sqrtPos wσ * sqrtPos wσ) := by rw [sqrtPos_sq wσ hσ]
    _ = (Q * Φ.K k * sqrtPos wσ) * sqrtPos wσ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hQKs, Matrix.zero_mul]

theorem kTilde_eq_zero_of_eig_zero {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) {σmat : Matrix m m ℂ}
    (hσ : IsPosSemidef σmat) (wσ : SpectralWitness σmat)
    (wτ : SpectralWitness (Φ.apply σmat)) (k : ι)
    {a : m} {b : n} (ha : 0 < wσ.eigs a) (hb : wτ.eigs b = 0) :
    (wτ.Uᴴ * Φ.K k * wσ.U) b a = 0 := by
  have h0 := one_sub_supportProj_kraus_mul_self_eq_zero Φ hσ wσ wτ k
  have hConj : wτ.Uᴴ * ((1 - supportProj wτ) * Φ.K k * σmat) * wσ.U = 0 := by
    rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have hDQ : wτ.Uᴴ * (1 - supportProj wτ) * wτ.U =
      Matrix.diagonal (fun b' => ((if 0 < wτ.eigs b' then (0 : ℝ) else 1 : ℝ) : ℂ)) := by
    rw [one_sub_supportProj_eq, SpectralWitness.funcApply]
    calc
      wτ.Uᴴ * (wτ.U * Matrix.diagonal (fun b' => ((if 0 < wτ.eigs b' then (0 : ℝ) else 1 : ℝ) : ℂ)) *
          wτ.Uᴴ) * wτ.U
          = (wτ.Uᴴ * wτ.U) * Matrix.diagonal (fun b' => ((if 0 < wτ.eigs b' then (0 : ℝ) else 1 : ℝ) : ℂ)) *
              (wτ.Uᴴ * wτ.U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun b' => ((if 0 < wτ.eigs b' then (0 : ℝ) else 1 : ℝ) : ℂ)) := by
        rw [wτ.unitary.1, Matrix.one_mul, Matrix.mul_one]
  have hDσ : wσ.Uᴴ * σmat * wσ.U = Matrix.diagonal (fun a' => (wσ.eigs a' : ℂ)) := by
    rw [show wσ.Uᴴ * σmat * wσ.U =
        wσ.Uᴴ * (wσ.U * Matrix.diagonal (fun a' => (wσ.eigs a' : ℂ)) * wσ.Uᴴ) * wσ.U from
      congrArg (fun M => wσ.Uᴴ * M * wσ.U) wσ.decomp]
    calc
      wσ.Uᴴ * (wσ.U * Matrix.diagonal (fun a' => (wσ.eigs a' : ℂ)) * wσ.Uᴴ) * wσ.U
          = (wσ.Uᴴ * wσ.U) * Matrix.diagonal (fun a' => (wσ.eigs a' : ℂ)) * (wσ.Uᴴ * wσ.U) := by
        simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun a' => (wσ.eigs a' : ℂ)) := by
        rw [wσ.unitary.1, Matrix.one_mul, Matrix.mul_one]
  have hProd : Matrix.diagonal (fun b' => ((if 0 < wτ.eigs b' then (0 : ℝ) else 1 : ℝ) : ℂ)) *
      (wτ.Uᴴ * Φ.K k * wσ.U) * Matrix.diagonal (fun a' => (wσ.eigs a' : ℂ)) = 0 := by
    calc
      Matrix.diagonal (fun b' => ((if 0 < wτ.eigs b' then (0 : ℝ) else 1 : ℝ) : ℂ)) *
          (wτ.Uᴴ * Φ.K k * wσ.U) * Matrix.diagonal (fun a' => (wσ.eigs a' : ℂ))
          = (wτ.Uᴴ * (1 - supportProj wτ) * wτ.U) * (wτ.Uᴴ * Φ.K k * wσ.U) * (wσ.Uᴴ * σmat * wσ.U) := by
        rw [hDQ, hDσ]
      _ = wτ.Uᴴ * (1 - supportProj wτ) * (wτ.U * wτ.Uᴴ) * Φ.K k * (wσ.U * wσ.Uᴴ) * σmat * wσ.U := by
        simp only [Matrix.mul_assoc]
      _ = wτ.Uᴴ * ((1 - supportProj wτ) * Φ.K k * σmat) * wσ.U := by
        rw [wτ.unitary.2, wσ.unitary.2, Matrix.mul_one, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = 0 := hConj
  have hEntry := congrFun (congrFun hProd b) a
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply, hb, lt_self_iff_false,
    ↓reduceIte, Complex.ofReal_one, one_mul] at hEntry
  have hane : (wσ.eigs a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
  exact (mul_eq_zero.mp hEntry).resolve_right hane

theorem petzSupport_inr_comp_trace_eq_zero {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Nonempty m]
    (Φ : KrausChannel ι m n) {σmat : Matrix m m ℂ}
    (hσ : IsPosSemidef σmat) (wσ : SpectralWitness σmat)
    (wτ : SpectralWitness (Φ.apply σmat)) (hτ : IsPosSemidef (Φ.apply σmat))
    (j : n) (k : ι) :
    (σmat * ((petzSupportChannel Φ wσ wτ hσ hτ).comp Φ).K (Sum.inr j, k)).trace = 0 := by
  have hQKs := one_sub_supportProj_kraus_mul_self_eq_zero Φ hσ wσ wτ k
  let Q : Matrix n n ℂ := 1 - supportProj wτ
  have hQh : Qᴴ = Q := (one_sub_supportProj_isHermitian wτ).eq
  let u₀ : m → ℂ := Pi.single (Classical.arbitrary m) (1 : ℂ)
  have hMul : ((petzSupportChannel Φ wσ wτ hσ hτ).comp Φ).K (Sum.inr j, k) * σmat = 0 := by
    change (Matrix.vecMulVec u₀ (fun r => star (Q r j)) * Φ.K k) * σmat = 0
    ext a b
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.zero_apply]
    have hsum : ∑ c : n, Matrix.vecMulVec u₀ (fun r => star (Q r j)) a c * (Φ.K k * σmat) c b =
        u₀ a * (Q * (Φ.K k * σmat)) j b := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hQc : star (Q c j) = Q j c := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hQh j) c
      simp only [Matrix.vecMulVec_apply, hQc, mul_assoc]
    rw [hsum, ← Matrix.mul_assoc]
    have h0 : (Q * Φ.K k * σmat) j b = 0 := congrFun (congrFun hQKs j) b
    rw [h0, mul_zero]
  rw [Matrix.trace_mul_comm, hMul, Matrix.trace_zero]

theorem bkSupportZ_le_one {ι ι' m n : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) (R : KrausChannel ι' n m)
    (σ : DensityState m) (wσ : SpectralWitness σ.mat)
    (wτ : SpectralWitness (Φ.apply σ.mat)) :
    ∑ pq : (m × n) × (m × n),
        ‖∑ j : ι', bkSupportAop wσ wτ R j pq.1 * star (bkSupportAop wσ wτ R j pq.2)‖ ^ 2 ≤ 1 := by
  let s : m → ℝ := wσ.eigs
  let t : n → ℝ := wτ.eigs
  have hs_nn : ∀ a, 0 ≤ s a := wσ.eigs_nonneg_of_psd σ.psd
  have ht_nn : ∀ b, 0 ≤ t b := wτ.eigs_nonneg_of_psd (Φ.apply_psd σ.psd)
  let α : m → ℝ := fun a => Real.sqrt (Real.sqrt (s a))
  let β : n → ℝ := fun b => Real.sqrt (Real.sqrt (t b))
  have hα_sq : ∀ a, α a * α a = Real.sqrt (s a) := fun a =>
    Real.mul_self_sqrt (Real.sqrt_nonneg (s a))
  have hβ_sq : ∀ b, β b * β b = Real.sqrt (t b) := fun b =>
    Real.mul_self_sqrt (Real.sqrt_nonneg (t b))
  let Ltilde : ι' → Matrix m n ℂ := fun j => wσ.Uᴴ * R.K j * wτ.U
  let W : m × ι' → m × ι' → ℂ := fun aj a'j' =>
    ∑ b : n, (Real.sqrt (t b) : ℂ) * Ltilde aj.2 aj.1 b * star (Ltilde a'j'.2 a'j'.1 b)
  have hZ_rewrite :
      ∑ pq : (m × n) × (m × n),
          ‖∑ j : ι', bkSupportAop wσ wτ R j pq.1 * star (bkSupportAop wσ wτ R j pq.2)‖ ^ 2 =
        ∑ jj' : ι' × ι', ‖∑ a : m, (Real.sqrt (s a) : ℂ) * W (a, jj'.1) (a, jj'.2)‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    rw [normSq_gram_eq (bkSupportAop wσ wτ R)]
    rw [Fintype.sum_prod_type
      (f := fun jj' : ι' × ι' => ‖∑ a : m, (Real.sqrt (s a) : ℂ) * W (a, jj'.1) (a, jj'.2)‖ ^ 2)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ =>
      congrArg (· ^ 2) (congrArg norm ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [W, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hst : 0 < s a * t b
    · have hsq_s : ((α a : ℂ) * (α a : ℂ)) = (Real.sqrt (s a) : ℂ) := by
        rw [← Complex.ofReal_mul, hα_sq a]
      have hsq_t : ((β b : ℂ) * (β b : ℂ)) = (Real.sqrt (t b) : ℂ) := by
        rw [← Complex.ofReal_mul, hβ_sq b]
      simp only [bkSupportAop, show 0 < wσ.eigs a * wτ.eigs b from hst, ↓reduceIte,
        Complex.star_def, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
      dsimp only [s, t, α, β, Ltilde] at hsq_s hsq_t ⊢
      calc
        ((Real.sqrt (Real.sqrt (wσ.eigs a)) : ℂ) * (Real.sqrt (Real.sqrt (wτ.eigs b)) : ℂ)) *
            (wσ.Uᴴ * R.K j * wτ.U) a b *
            ((Real.sqrt (Real.sqrt (wσ.eigs a)) : ℂ) * (Real.sqrt (Real.sqrt (wτ.eigs b)) : ℂ) *
              (starRingEnd ℂ) ((wσ.Uᴴ * R.K j' * wτ.U) a b))
            = ((Real.sqrt (Real.sqrt (wσ.eigs a)) : ℂ) * (Real.sqrt (Real.sqrt (wσ.eigs a)) : ℂ)) *
                (((Real.sqrt (Real.sqrt (wτ.eigs b)) : ℂ) * (Real.sqrt (Real.sqrt (wτ.eigs b)) : ℂ)) *
                  (wσ.Uᴴ * R.K j * wτ.U) a b *
                  (starRingEnd ℂ) ((wσ.Uᴴ * R.K j' * wτ.U) a b)) := by ring
        _ = (Real.sqrt (wσ.eigs a) : ℂ) * ((Real.sqrt (wτ.eigs b) : ℂ) *
              (wσ.Uᴴ * R.K j * wτ.U) a b * star ((wσ.Uᴴ * R.K j' * wτ.U) a b)) := by
            rw [hsq_s, hsq_t, Complex.star_def]
    · have hst0 : s a * t b = 0 := le_antisymm (not_lt.mp hst) (mul_nonneg (hs_nn a) (ht_nn b))
      simp only [bkSupportAop, show ¬ (0 < wσ.eigs a * wτ.eigs b) from hst, ↓reduceIte, zero_mul,
        star_zero, mul_zero]
      rcases mul_eq_zero.mp hst0 with hsa | htb
      · simp [hsa]
      · simp [htb]
  have hCS_a : ∀ j j',
      ‖∑ a : m, (Real.sqrt (s a) : ℂ) * W (a, j) (a, j')‖ ^ 2 ≤
        (∑ a : m, s a) * (∑ a : m, ‖W (a, j) (a, j')‖ ^ 2) := fun j j' => by
    have h1 : ‖∑ a : m, (Real.sqrt (s a) : ℂ) * W (a, j) (a, j')‖ ≤
        ∑ a : m, Real.sqrt (s a) * ‖W (a, j) (a, j')‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine h2.trans ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun a _ => Real.sq_sqrt (hs_nn a)
  have hs_sum : ∑ a : m, s a = 1 := by
    have htr := wσ.trace_funcApply id
    rw [wσ.funcApply_id, σ.trace_one] at htr
    have hre := congrArg Complex.re htr
    simpa [Complex.re_sum, s] using hre.symm
  have hW_sum : ∑ jj' : ι' × ι', ∑ a : m, ∑ a' : m, ‖W (a, jj'.1) (a', jj'.2)‖ ^ 2 = 1 := by
    let Yop : n → m × ι' → ℂ := fun b aj => (β b : ℂ) * Ltilde aj.2 aj.1 b
    have hW_eq : ∀ aj a'j' : m × ι', W aj a'j' = ∑ b : n, Yop b aj * star (Yop b a'j') :=
      fun aj a'j' => Finset.sum_congr rfl fun b _ => by
        simp only [Yop, Complex.star_def, map_mul, Complex.conj_ofReal]
        have hsq_t : ((β b : ℂ) * (β b : ℂ)) = (Real.sqrt (t b) : ℂ) := by
          rw [← Complex.ofReal_mul, hβ_sq b]
        calc
          (Real.sqrt (t b) : ℂ) * Ltilde aj.2 aj.1 b * (starRingEnd ℂ) (Ltilde a'j'.2 a'j'.1 b)
              = ((β b : ℂ) * (β b : ℂ)) * Ltilde aj.2 aj.1 b *
                  (starRingEnd ℂ) (Ltilde a'j'.2 a'j'.1 b) := by rw [hsq_t]
          _ = (β b : ℂ) * Ltilde aj.2 aj.1 b *
                ((β b : ℂ) * (starRingEnd ℂ) (Ltilde a'j'.2 a'j'.1 b)) := by ring
    have hL_tp : ∑ j : ι', (Ltilde j)ᴴ * Ltilde j = 1 := by
      calc
        ∑ j : ι', (wσ.Uᴴ * R.K j * wτ.U)ᴴ * (wσ.Uᴴ * R.K j * wτ.U)
            = ∑ j : ι', wτ.Uᴴ * ((R.K j)ᴴ * (wσ.U * wσ.Uᴴ) * R.K j) * wτ.U := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = wτ.Uᴴ * (∑ j : ι', (R.K j)ᴴ * R.K j) * wτ.U := by
          simp only [wσ.unitary.2, Matrix.mul_one, Matrix.mul_sum, Matrix.sum_mul]
        _ = 1 := by rw [R.tp, Matrix.mul_one, wτ.unitary.1]
    have hY_inner : ∀ b b' : n, ∑ aj : m × ι', Yop b aj * star (Yop b' aj) =
        if b = b' then (Real.sqrt (t b) : ℂ) else 0 := fun b b' => by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hsum_L : ∑ j : ι', ∑ a : m, Ltilde j a b * star (Ltilde j a b') =
          if b = b' then 1 else 0 := by
        have hEntry := congrFun (congrFun hL_tp b') b
        rw [Matrix.sum_apply] at hEntry
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hEntry
        have hcomm : ∑ j : ι', ∑ a : m, Ltilde j a b * star (Ltilde j a b') =
            ∑ j : ι', ∑ a : m, star (Ltilde j a b') * Ltilde j a b :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
        rw [hcomm, hEntry]
        by_cases hbb' : b = b'
        · subst hbb'; simp
        · simp [hbb', Matrix.one_apply_ne (Ne.symm hbb')]
      calc
        ∑ j : ι', ∑ a : m, Yop b (a, j) * star (Yop b' (a, j))
            = ((β b : ℂ) * (β b' : ℂ)) * ∑ j : ι', ∑ a : m, Ltilde j a b * star (Ltilde j a b') := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Yop, Complex.star_def, map_mul, Complex.conj_ofReal]
          ring
        _ = ((β b : ℂ) * (β b' : ℂ)) * (if b = b' then 1 else 0) := by rw [hsum_L]
        _ = if b = b' then (Real.sqrt (t b) : ℂ) else 0 := by
          by_cases hbb' : b = b'
          · subst hbb'
            simp only [↓reduceIte, mul_one]
            rw [← Complex.ofReal_mul, hβ_sq b]
          · simp [hbb']
    have hPerm : ∑ jj' : ι' × ι', ∑ a : m, ∑ a' : m, ‖W (a, jj'.1) (a', jj'.2)‖ ^ 2 =
        ∑ aj : m × ι', ∑ a'j' : m × ι', ‖W aj a'j'‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      rw [Fintype.sum_prod_type (f := fun aj : m × ι' => ∑ a'j' : m × ι', ‖W aj a'j'‖ ^ 2)]
      simp_rw [Fintype.sum_prod_type (f := fun a'j' : m × ι' => ‖W _ a'j'‖ ^ 2)]
      calc
        ∑ j : ι', ∑ j' : ι', ∑ a : m, ∑ a' : m, ‖W (a, j) (a', j')‖ ^ 2
            = ∑ j : ι', ∑ a : m, ∑ j' : ι', ∑ a' : m, ‖W (a, j) (a', j')‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ a : m, ∑ j : ι', ∑ j' : ι', ∑ a' : m, ‖W (a, j) (a', j')‖ ^ 2 :=
          Finset.sum_comm
        _ = ∑ a : m, ∑ j : ι', ∑ a' : m, ∑ j' : ι', ‖W (a, j) (a', j')‖ ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    rw [hPerm]
    simp_rw [hW_eq]
    rw [normSq_gram_eq Yop]
    simp_rw [hY_inner]
    have ht_sum : ∑ b : n, t b = 1 := by
      have htr := wτ.trace_funcApply id
      rw [wτ.funcApply_id, Φ.apply_trace, σ.trace_one] at htr
      have hre := congrArg Complex.re htr
      simpa [Complex.re_sum, t] using hre.symm
    calc
      ∑ b : n, ∑ b' : n, ‖if b = b' then (Real.sqrt (t b) : ℂ) else 0‖ ^ 2
          = ∑ b : n, ‖(Real.sqrt (t b) : ℂ)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hne; simp [hne.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      _ = ∑ b : n, t b := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (ht_nn b)]
      _ = 1 := ht_sum
  rw [hZ_rewrite]
  calc
    ∑ jj' : ι' × ι', ‖∑ a : m, (Real.sqrt (s a) : ℂ) * W (a, jj'.1) (a, jj'.2)‖ ^ 2
        ≤ ∑ jj' : ι' × ι', ∑ a : m, ‖W (a, jj'.1) (a, jj'.2)‖ ^ 2 := by
      refine Finset.sum_le_sum fun jj' _ => ?_
      simpa [hs_sum] using hCS_a jj'.1 jj'.2
    _ ≤ ∑ jj' : ι' × ι', ∑ a : m, ∑ a' : m, ‖W (a, jj'.1) (a', jj'.2)‖ ^ 2 := by
      refine Finset.sum_le_sum fun jj' _ => Finset.sum_le_sum fun a _ =>
        Finset.single_le_sum (f := fun a' : m => ‖W (a, jj'.1) (a', jj'.2)‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    _ = 1 := hW_sum

theorem bkSupportPetzTrace_eq {ι m n : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Nonempty m]
    (Φ : KrausChannel ι m n) (σ : DensityState m) (wσ : SpectralWitness σ.mat)
    (wτ : SpectralWitness (Φ.apply σ.mat)) (hτ : IsPosSemidef (Φ.apply σ.mat)) (k₁ k₂ : ι) :
    (σ.mat * ((petzSupportChannel Φ wσ wτ σ.psd hτ).comp Φ).K (Sum.inl k₂, k₁)).trace =
      ∑ p : m × n, bkSupportBop wσ wτ Φ k₁ p * star (bkSupportBop wσ wτ Φ k₂ p) := by
  let s : m → ℝ := wσ.eigs
  let t : n → ℝ := wτ.eigs
  have hs_nn : ∀ a, 0 ≤ s a := wσ.eigs_nonneg_of_psd σ.psd
  have ht_nn : ∀ b, 0 ≤ t b := wτ.eigs_nonneg_of_psd hτ
  let α : m → ℝ := fun a => Real.sqrt (Real.sqrt (s a))
  let β : n → ℝ := fun b => Real.sqrt (Real.sqrt (t b))
  have hα_sq : ∀ a, α a * α a = Real.sqrt (s a) := fun a =>
    Real.mul_self_sqrt (Real.sqrt_nonneg (s a))
  have hβ_sq : ∀ b, β b * β b = Real.sqrt (t b) := fun b =>
    Real.mul_self_sqrt (Real.sqrt_nonneg (t b))
  let Ktilde : ι → Matrix n m ℂ := fun k => wτ.Uᴴ * Φ.K k * wσ.U
  have hMat : σ.mat * ((petzSupportChannel Φ wσ wτ σ.psd hτ).comp Φ).K (Sum.inl k₂, k₁) =
      wσ.U * Matrix.diagonal (fun a => ((s a * Real.sqrt (s a) : ℝ) : ℂ)) * (Ktilde k₂)ᴴ *
        Matrix.diagonal (fun b => ((if 0 < t b then (Real.sqrt (t b))⁻¹ else 0 : ℝ) : ℂ)) *
        Ktilde k₁ * wσ.Uᴴ := by
    have hcompK : ((petzSupportChannel Φ wσ wτ σ.psd hτ).comp Φ).K (Sum.inl k₂, k₁) =
        sqrtPos wσ * (Φ.K k₂)ᴴ * pinvSqrtPos wτ * Φ.K k₁ := rfl
    have hσ32 : σ.mat * sqrtPos wσ =
        wσ.U * Matrix.diagonal (fun a => ((s a * Real.sqrt (s a) : ℝ) : ℂ)) * wσ.Uᴴ := by
      calc
        σ.mat * sqrtPos wσ
            = wσ.funcApply id * wσ.funcApply (fun x => if 0 < x then Real.sqrt x else 0) := by
          rw [wσ.funcApply_id]; rfl
        _ = wσ.funcApply (fun x => id x * (if 0 < x then Real.sqrt x else 0)) :=
          wσ.funcApply_mul _ _
        _ = wσ.funcApply (fun x => x * Real.sqrt x) := by
          refine wσ.funcApply_congr fun a => ?_
          by_cases ha : 0 < wσ.eigs a
          · simp [ha]
          · have h0 : wσ.eigs a = 0 := le_antisymm (not_lt.mp ha) (hs_nn a)
            simp [h0]
        _ = wσ.U * Matrix.diagonal (fun a => ((s a * Real.sqrt (s a) : ℝ) : ℂ)) * wσ.Uᴴ := rfl
    have hτinvDef : pinvSqrtPos wτ =
        wτ.U * Matrix.diagonal (fun b => ((if 0 < t b then (Real.sqrt (t b))⁻¹ else 0 : ℝ) : ℂ)) *
          wτ.Uᴴ := rfl
    rw [hcompK]
    calc
      σ.mat * (sqrtPos wσ * (Φ.K k₂)ᴴ * pinvSqrtPos wτ * Φ.K k₁)
          = (σ.mat * sqrtPos wσ) * (Φ.K k₂)ᴴ * pinvSqrtPos wτ * Φ.K k₁ := by
        simp only [Matrix.mul_assoc]
      _ = wσ.U * Matrix.diagonal (fun a => ((s a * Real.sqrt (s a) : ℝ) : ℂ)) *
            (wσ.Uᴴ * (Φ.K k₂)ᴴ * (wτ.U * wτ.Uᴴ)) *
            (wτ.U * Matrix.diagonal (fun b => ((if 0 < t b then (Real.sqrt (t b))⁻¹ else 0 : ℝ) : ℂ)) *
              wτ.Uᴴ) * Φ.K k₁ * (wσ.U * wσ.Uᴴ) := by
        rw [hσ32, hτinvDef, wτ.unitary.2, wσ.unitary.2, Matrix.mul_one, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = wσ.U * Matrix.diagonal (fun a => ((s a * Real.sqrt (s a) : ℝ) : ℂ)) * (Ktilde k₂)ᴴ *
            Matrix.diagonal (fun b => ((if 0 < t b then (Real.sqrt (t b))⁻¹ else 0 : ℝ) : ℂ)) *
            Ktilde k₁ * wσ.Uᴴ := by
        simp only [Ktilde, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc wτ.Uᴴ wτ.U, wτ.unitary.1, Matrix.one_mul]
  calc
    (σ.mat * ((petzSupportChannel Φ wσ wτ σ.psd hτ).comp Φ).K (Sum.inl k₂, k₁)).trace
        = (wσ.U * (Matrix.diagonal (fun a => ((s a * Real.sqrt (s a) : ℝ) : ℂ)) * (Ktilde k₂)ᴴ *
            Matrix.diagonal (fun b => ((if 0 < t b then (Real.sqrt (t b))⁻¹ else 0 : ℝ) : ℂ)) *
            Ktilde k₁ * wσ.Uᴴ)).trace := by
      rw [hMat]; simp only [Matrix.mul_assoc]
    _ = (Matrix.diagonal (fun a => ((s a * Real.sqrt (s a) : ℝ) : ℂ)) * (Ktilde k₂)ᴴ *
            Matrix.diagonal (fun b => ((if 0 < t b then (Real.sqrt (t b))⁻¹ else 0 : ℝ) : ℂ)) *
            Ktilde k₁ * (wσ.Uᴴ * wσ.U)).trace := by
      rw [Matrix.trace_mul_comm wσ.U]; simp only [Matrix.mul_assoc]
    _ = (Matrix.diagonal (fun a => ((s a * Real.sqrt (s a) : ℝ) : ℂ)) *
            ((Ktilde k₂)ᴴ *
              Matrix.diagonal (fun b => ((if 0 < t b then (Real.sqrt (t b))⁻¹ else 0 : ℝ) : ℂ)) *
              Ktilde k₁)).trace := by
      rw [wσ.unitary.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = ∑ a : m, ∑ b : n,
          ((s a * Real.sqrt (s a) : ℝ) : ℂ) * star (Ktilde k₂ b a) *
            ((if 0 < t b then (Real.sqrt (t b))⁻¹ else 0 : ℝ) : ℂ) * Ktilde k₁ b a := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
        mul_ite, mul_zero, Matrix.conjTranspose_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte]; ring
        · intro x _ hxne; exact if_neg hxne
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro x _ hxne; exact if_neg hxne.symm
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    _ = ∑ p : m × n, bkSupportBop wσ wτ Φ k₁ p * star (bkSupportBop wσ wτ Φ k₂ p) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hst : 0 < s a * t b
      · have hs_pos : 0 < s a := by
          rcases lt_or_eq_of_le (hs_nn a) with h | h
          · exact h
          · simp [← h] at hst
        have ht_pos : 0 < t b := by
          rcases lt_or_eq_of_le (ht_nn b) with h | h
          · exact h
          · simp [← h] at hst
        simp only [bkSupportBop, show 0 < wσ.eigs a * wτ.eigs b from hst, ↓reduceIte,
          show 0 < t b from ht_pos, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal,
          Complex.ofReal_mul, Complex.ofReal_inv]
        have hs_eq : (Real.sqrt (s a) : ℂ) * (α a : ℂ) * ((Real.sqrt (s a) : ℂ) * (α a : ℂ)) =
            (s a : ℂ) * (Real.sqrt (s a) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
          congr 1
          calc
            Real.sqrt (s a) * α a * (Real.sqrt (s a) * α a)
                = (Real.sqrt (s a) * Real.sqrt (s a)) * (α a * α a) := by ring
            _ = s a * Real.sqrt (s a) := by
              rw [Real.mul_self_sqrt (le_of_lt hs_pos), hα_sq a]
        have ht_eq : ((β b : ℂ)⁻¹ * (β b : ℂ)⁻¹) = ((Real.sqrt (t b))⁻¹ : ℂ) := by
          rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, hβ_sq b, Complex.ofReal_inv]
        dsimp only [s, t, α, β, Ktilde] at hs_eq ht_eq ⊢
        calc
          (wσ.eigs a : ℂ) * (Real.sqrt (wσ.eigs a) : ℂ) *
              (starRingEnd ℂ) ((wτ.Uᴴ * Φ.K k₂ * wσ.U) b a) *
              ((Real.sqrt (wτ.eigs b))⁻¹ : ℂ) * (wτ.Uᴴ * Φ.K k₁ * wσ.U) b a
              = ((Real.sqrt (wσ.eigs a) : ℂ) * (Real.sqrt (Real.sqrt (wσ.eigs a)) : ℂ) *
                  ((Real.sqrt (wσ.eigs a) : ℂ) * (Real.sqrt (Real.sqrt (wσ.eigs a)) : ℂ))) *
                  (starRingEnd ℂ) ((wτ.Uᴴ * Φ.K k₂ * wσ.U) b a) *
                  ((Real.sqrt (Real.sqrt (wτ.eigs b)) : ℂ)⁻¹ *
                    (Real.sqrt (Real.sqrt (wτ.eigs b)) : ℂ)⁻¹) *
                  (wτ.Uᴴ * Φ.K k₁ * wσ.U) b a := by
            rw [hs_eq, ht_eq]
          _ = ((Real.sqrt (wσ.eigs a) : ℂ) * (Real.sqrt (Real.sqrt (wσ.eigs a)) : ℂ) *
                  (Real.sqrt (Real.sqrt (wτ.eigs b)) : ℂ)⁻¹) *
                  (wτ.Uᴴ * Φ.K k₁ * wσ.U) b a *
                ((Real.sqrt (wσ.eigs a) : ℂ) * (Real.sqrt (Real.sqrt (wσ.eigs a)) : ℂ) *
                  (Real.sqrt (Real.sqrt (wτ.eigs b)) : ℂ)⁻¹ *
                  (starRingEnd ℂ) ((wτ.Uᴴ * Φ.K k₂ * wσ.U) b a)) := by
            ring
      · have hst0 : s a * t b = 0 := le_antisymm (not_lt.mp hst) (mul_nonneg (hs_nn a) (ht_nn b))
        simp only [bkSupportBop, show ¬ (0 < wσ.eigs a * wτ.eigs b) from hst, ↓reduceIte, zero_mul,
          star_zero, mul_zero]
        rcases mul_eq_zero.mp hst0 with hsa | htb
        · rw [hsa]; simp
        · rw [htb]; simp

theorem bkSupportX_eq {ι m n : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Nonempty m]
    (Φ : KrausChannel ι m n) (σ : DensityState m) (wσ : SpectralWitness σ.mat)
    (wτ : SpectralWitness (Φ.apply σ.mat)) (hτ : IsPosSemidef (Φ.apply σ.mat)) :
    ∑ pq : (m × n) × (m × n),
        ‖∑ k : ι, bkSupportBop wσ wτ Φ k pq.1 * star (bkSupportBop wσ wτ Φ k pq.2)‖ ^ 2 =
      entanglementFidelity σ.mat ((petzSupportChannel Φ wσ wτ σ.psd hτ).comp Φ) := by
  have hNorm := normSq_gram_eq (bkSupportBop wσ wτ Φ)
  rw [Fintype.sum_prod_type, hNorm]
  unfold entanglementFidelity
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  have hInr0 : ∑ j : n, ∑ k₁ : ι,
      ‖(σ.mat * ((petzSupportChannel Φ wσ wτ σ.psd hτ).comp Φ).K (Sum.inr j, k₁)).trace‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k₁ _ => ?_
    rw [petzSupport_inr_comp_trace_eq_zero Φ σ.psd wσ wτ hτ j k₁]
    simp
  rw [hInr0, add_zero, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  rw [bkSupportPetzTrace_eq Φ σ wσ wτ hτ k₂ k₁]

/-- **Generalized Rank-Deficient Barnum–Knill Bound (`barnum_knill_petz_support_bound`):**
For every competitor CPTP recovery `R : KrausChannel ι' n m` and arbitrary (possibly rank-deficient)
`σ : DensityState m`, `(F_e(σ, R ∘ Φ))² ≤ F_e(σ, R_{σ,Φ} ∘ Φ)` with `petzSupportChannel`. -/
theorem barnum_knill_petz_support_bound {ι ι' m n : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) (R : KrausChannel ι' n m)
    (σ : DensityState m) (wσ : SpectralWitness σ.mat)
    (wτ : SpectralWitness (Φ.apply σ.mat)) :
    letI := σ.nonempty
    (entanglementFidelity σ.mat (R.comp Φ)) ^ 2 ≤
      entanglementFidelity σ.mat
        ((petzSupportChannel Φ wσ wτ σ.psd (Φ.apply_psd σ.psd)).comp Φ) := by
  letI := σ.nonempty
  have hτ : IsPosSemidef (Φ.apply σ.mat) := Φ.apply_psd σ.psd
  let s : m → ℝ := wσ.eigs
  let t : n → ℝ := wτ.eigs
  have hs_nn : ∀ a, 0 ≤ s a := wσ.eigs_nonneg_of_psd σ.psd
  have ht_nn : ∀ b, 0 ≤ t b := wτ.eigs_nonneg_of_psd hτ
  let α : m → ℝ := fun a => Real.sqrt (Real.sqrt (s a))
  let β : n → ℝ := fun b => Real.sqrt (Real.sqrt (t b))
  have hα_sq : ∀ a, α a * α a = Real.sqrt (s a) := fun a =>
    Real.mul_self_sqrt (Real.sqrt_nonneg (s a))
  let Ltilde : ι' → Matrix m n ℂ := fun j => wσ.Uᴴ * R.K j * wτ.U
  let Ktilde : ι → Matrix n m ℂ := fun k => wτ.Uᴴ * Φ.K k * wσ.U
  let Z : m × n → m × n → ℂ := fun p q =>
    ∑ j : ι', bkSupportAop wσ wτ R j p * star (bkSupportAop wσ wτ R j q)
  let X : m × n → m × n → ℂ := fun p q =>
    ∑ k : ι, bkSupportBop wσ wτ Φ k p * star (bkSupportBop wσ wτ Φ k q)
  have hM_eq : ∀ j k, (σ.mat * (R.comp Φ).K (j, k)).trace =
      ∑ p : m × n, bkSupportAop wσ wτ R j p * bkSupportBop wσ wτ Φ k p := by
    intro j k
    have htr : (σ.mat * (R.K j * Φ.K k)).trace =
        (Matrix.diagonal (fun a => (s a : ℂ)) * Ltilde j * Ktilde k).trace := by
      calc
        (σ.mat * (R.K j * Φ.K k)).trace
            = ((wσ.U * Matrix.diagonal (fun a => (s a : ℂ)) * wσ.Uᴴ) * (R.K j * Φ.K k)).trace := by
          conv_lhs => rw [wσ.decomp]
        _ = (wσ.U * (Matrix.diagonal (fun a => (s a : ℂ)) * wσ.Uᴴ * (R.K j * Φ.K k))).trace := by
          simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun a => (s a : ℂ)) * wσ.Uᴴ * (R.K j * Φ.K k) * wσ.U).trace :=
          Matrix.trace_mul_comm wσ.U _
        _ = (Matrix.diagonal (fun a => (s a : ℂ)) *
              (wσ.Uᴴ * R.K j * (wτ.U * wτ.Uᴴ) * Φ.K k * wσ.U)).trace := by
          rw [wτ.unitary.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun a => (s a : ℂ)) * Ltilde j * Ktilde k).trace := by
          simp only [Ltilde, Ktilde, Matrix.mul_assoc]
    change (σ.mat * (R.K j * Φ.K k)).trace = _
    rw [htr, Matrix.trace, Fintype.sum_prod_type]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hst : 0 < s a * t b
      · have hs_pos : 0 < s a := by
          rcases lt_or_eq_of_le (hs_nn a) with h | h
          · exact h
          · simp [← h] at hst
        have ht_pos : 0 < t b := by
          rcases lt_or_eq_of_le (ht_nn b) with h | h
          · exact h
          · simp [← h] at hst
        have hs_factor : α a * (Real.sqrt (s a) * α a) = s a := by
          calc
            α a * (Real.sqrt (s a) * α a) = (α a * α a) * Real.sqrt (s a) := by ring
            _ = Real.sqrt (s a) * Real.sqrt (s a) := by rw [hα_sq a]
            _ = s a := Real.mul_self_sqrt (le_of_lt hs_pos)
        have hβ_pos : 0 < β b := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ht_pos)
        have hβne : (β b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hβ_pos)
        have hαs : ((α a : ℂ) * (Real.sqrt (s a) : ℂ) * (α a : ℂ)) = (s a : ℂ) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
          congr 1
          linear_combination hs_factor
        simp only [bkSupportAop, bkSupportBop, show 0 < wσ.eigs a * wτ.eigs b from hst, ↓reduceIte,
          Complex.ofReal_mul, Complex.ofReal_inv]
        dsimp only [s, t, α, β, Ltilde, Ktilde] at hβne hαs ⊢
        calc
          (wσ.eigs a : ℂ) * (wσ.Uᴴ * R.K j * wτ.U) a b * (wτ.Uᴴ * Φ.K k * wσ.U) b a
              = ((Real.sqrt (Real.sqrt (wσ.eigs a)) : ℂ) * (Real.sqrt (wσ.eigs a) : ℂ) *
                  (Real.sqrt (Real.sqrt (wσ.eigs a)) : ℂ)) *
                  (wσ.Uᴴ * R.K j * wτ.U) a b * (wτ.Uᴴ * Φ.K k * wσ.U) b a := by
            rw [hαs]
          _ = (Real.sqrt (Real.sqrt (wσ.eigs a)) : ℂ) * (Real.sqrt (Real.sqrt (wτ.eigs b)) : ℂ) *
                (wσ.Uᴴ * R.K j * wτ.U) a b *
                ((Real.sqrt (wσ.eigs a) : ℂ) * (Real.sqrt (Real.sqrt (wσ.eigs a)) : ℂ) *
                  (Real.sqrt (Real.sqrt (wτ.eigs b)) : ℂ)⁻¹ * (wτ.Uᴴ * Φ.K k * wσ.U) b a) := by
            field_simp [hβne]
      · have hst0 : s a * t b = 0 := le_antisymm (not_lt.mp hst) (mul_nonneg (hs_nn a) (ht_nn b))
        simp only [bkSupportAop, bkSupportBop, show ¬ (0 < wσ.eigs a * wτ.eigs b) from hst,
          ↓reduceIte, zero_mul, mul_zero]
        rcases mul_eq_zero.mp hst0 with hsa | htb
        · rw [hsa]; simp
        · by_cases ha : 0 < s a
          · have hK0 := kTilde_eq_zero_of_eig_zero Φ σ.psd wσ wτ k ha htb
            dsimp only [Ktilde]
            rw [hK0, mul_zero]
          · have ha0 : s a = 0 := le_antisymm (not_lt.mp ha) (hs_nn a)
            rw [ha0]; simp
    · intro x _ hxne; exact Finset.sum_eq_zero fun b _ => if_neg hxne.symm
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hFe_eq : entanglementFidelity σ.mat (R.comp Φ) =
      (∑ pq : (m × n) × (m × n), Z pq.1 pq.2 * X pq.1 pq.2).re := by
    unfold entanglementFidelity
    rw [Fintype.sum_prod_type]
    have hterm : ∀ j k, ‖(σ.mat * (R.comp Φ).K (j, k)).trace‖ ^ 2 =
        ((∑ p : m × n, bkSupportAop wσ wτ R j p * bkSupportBop wσ wτ Φ k p) *
          star (∑ q : m × n, bkSupportAop wσ wτ R j q * bkSupportBop wσ wτ Φ k q)).re := fun j k => by
      rw [hM_eq j k, complex_norm_sq_eq_mul_conj_re]
    simp only [hterm, star_sum, star_mul', ← Complex.re_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Fintype.sum_prod_type]
    calc
      ∑ j : ι', ∑ k : ι, ∑ p : m × n, ∑ q : m × n,
          bkSupportAop wσ wτ R j p * bkSupportBop wσ wτ Φ k p *
            (star (bkSupportAop wσ wτ R j q) * star (bkSupportBop wσ wτ Φ k q))
          = ∑ p : m × n, ∑ q : m × n, ∑ j : ι', ∑ k : ι,
              bkSupportAop wσ wτ R j p * bkSupportBop wσ wτ Φ k p *
                (star (bkSupportAop wσ wτ R j q) * star (bkSupportBop wσ wτ Φ k q)) :=
        sum4_swap_prod _
      _ = ∑ p : m × n, ∑ q : m × n, Z p q * X p q := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        dsimp only [Z, X]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
  have hFe_le : entanglementFidelity σ.mat (R.comp Φ) ≤
      ∑ pq : (m × n) × (m × n), ‖Z pq.1 pq.2‖ * ‖X pq.1 pq.2‖ := by
    rw [hFe_eq]
    calc
      (∑ pq : (m × n) × (m × n), Z pq.1 pq.2 * X pq.1 pq.2).re
          ≤ ‖∑ pq : (m × n) × (m × n), Z pq.1 pq.2 * X pq.1 pq.2‖ := Complex.re_le_norm _
      _ ≤ ∑ pq : (m × n) × (m × n), ‖Z pq.1 pq.2 * X pq.1 pq.2‖ := norm_sum_le _ _
      _ = ∑ pq : (m × n) × (m × n), ‖Z pq.1 pq.2‖ * ‖X pq.1 pq.2‖ := by
        refine Finset.sum_congr rfl fun pq _ => norm_mul _ _
  have hCS : (entanglementFidelity σ.mat (R.comp Φ)) ^ 2 ≤
      (∑ pq : (m × n) × (m × n), ‖Z pq.1 pq.2‖ ^ 2) *
        (∑ pq : (m × n) × (m × n), ‖X pq.1 pq.2‖ ^ 2) := by
    have hsq : (entanglementFidelity σ.mat (R.comp Φ)) ^ 2 ≤
        (∑ pq : (m × n) × (m × n), ‖Z pq.1 pq.2‖ * ‖X pq.1 pq.2‖) ^ 2 :=
      pow_le_pow_left₀ (entanglementFidelity_nonneg σ.mat (R.comp Φ)) hFe_le 2
    exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
  have hZ_bound : ∑ pq : (m × n) × (m × n), ‖Z pq.1 pq.2‖ ^ 2 ≤ 1 :=
    bkSupportZ_le_one Φ R σ wσ wτ
  have hX_eq : ∑ pq : (m × n) × (m × n), ‖X pq.1 pq.2‖ ^ 2 =
      entanglementFidelity σ.mat ((petzSupportChannel Φ wσ wτ σ.psd hτ).comp Φ) :=
    bkSupportX_eq Φ σ wσ wτ hτ
  calc
    (entanglementFidelity σ.mat (R.comp Φ)) ^ 2
        ≤ (∑ pq : (m × n) × (m × n), ‖Z pq.1 pq.2‖ ^ 2) *
            (∑ pq : (m × n) × (m × n), ‖X pq.1 pq.2‖ ^ 2) := hCS
    _ ≤ 1 * (∑ pq : (m × n) × (m × n), ‖X pq.1 pq.2‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hZ_bound (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = entanglementFidelity σ.mat ((petzSupportChannel Φ wσ wτ σ.psd hτ).comp Φ) := by
      rw [one_mul, hX_eq]

/-! ## Section 3: Proposition 4C — Trace-Norm & Quantum `χ²₁`-Divergence Bounds -/

/-- Quantum `χ²₁`-divergence `Tr((ρ - σ) σ⁻¹ (ρ - σ))` for positive-definite `σ`. -/
noncomputable def chi2Divergence {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) (hσ : IsPosDef σ.mat) : ℝ :=
  letI := hσ.invertible
  ((ρ.mat - σ.mat) * σ.mat⁻¹ * (ρ.mat - σ.mat)).trace.re

theorem chi2Divergence_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) (hσ : IsPosDef σ.mat) :
    0 ≤ chi2Divergence ρ σ hσ := by
  unfold chi2Divergence
  have hΔ := (ρ.sub_isHermitian σ).eq
  have hPSD : IsPosSemidef ((ρ.mat - σ.mat) * σ.mat⁻¹ * (ρ.mat - σ.mat)) := by
    rw [show (ρ.mat - σ.mat) * σ.mat⁻¹ * (ρ.mat - σ.mat) =
        (ρ.mat - σ.mat)ᴴ * σ.mat⁻¹ * (ρ.mat - σ.mat) by rw [hΔ]]
    exact hσ.inv_posDef.psd.conj (ρ.mat - σ.mat)
  exact hPSD.trace_nonneg

/-- CPTP trace-distance data processing (delegating directly to `QuantumOperatorBase.traceDist_data_processing`). -/
theorem cptp_traceDist_data_processing {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) (ρ σ : DensityState m) :
    traceDist (Φ.applyDensity ρ) (Φ.applyDensity σ) ≤ traceDist ρ σ :=
  traceDist_data_processing Φ ρ σ

/-- **Data-Processing Inequality for Quantum `χ²₁`-Divergence (`chi2_data_processing`):**
Proved purely via `fromBlocks_schur_factor_isPosSemidef`, `KrausChannel.apply_fromBlocks_isPosSemidef`,
and `fromBlocks_isPosSemidef_iff_schur` (retaining `IsPosDef (Φ.apply σ.mat)`). -/
theorem chi2_data_processing {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) (ρ σ : DensityState m)
    (hσ : IsPosDef σ.mat) (hτ : IsPosDef (Φ.apply σ.mat)) :
    chi2Divergence (Φ.applyDensity ρ) (Φ.applyDensity σ) hτ ≤ chi2Divergence ρ σ hσ := by
  let Δ : Matrix m m ℂ := ρ.mat - σ.mat
  have hΔ : Δᴴ = Δ := (ρ.sub_isHermitian σ).eq
  have hBlock : IsPosSemidef (Matrix.fromBlocks (Δ * σ.mat⁻¹ * Δ) Δ Δ σ.mat) := by
    simpa [hΔ] using fromBlocks_schur_factor_isPosSemidef Δ hσ
  have hAppBlock : IsPosSemidef
      (Matrix.fromBlocks (Φ.apply (Δ * σ.mat⁻¹ * Δ)) (Φ.apply Δ) (Φ.apply Δ) (Φ.apply σ.mat)) :=
    Φ.apply_fromBlocks_isPosSemidef hBlock
  have hΦΔ : (Φ.apply Δ)ᴴ = Φ.apply Δ := (Φ.apply_isHermitian (ρ.sub_isHermitian σ)).eq
  have hSchur : IsPosSemidef
      (Φ.apply (Δ * σ.mat⁻¹ * Δ) - Φ.apply Δ * (Φ.apply σ.mat)⁻¹ * Φ.apply Δ) := by
    rw [show Φ.apply (Δ * σ.mat⁻¹ * Δ) - Φ.apply Δ * (Φ.apply σ.mat)⁻¹ * Φ.apply Δ =
        Φ.apply (Δ * σ.mat⁻¹ * Δ) - Φ.apply Δ * (Φ.apply σ.mat)⁻¹ * (Φ.apply Δ)ᴴ by rw [hΦΔ],
      ← fromBlocks_isPosSemidef_iff_schur hτ]
    simpa [hΦΔ] using hAppBlock
  have htr : 0 ≤ (Φ.apply (Δ * σ.mat⁻¹ * Δ) - Φ.apply Δ * (Φ.apply σ.mat)⁻¹ * Φ.apply Δ).trace.re :=
    hSchur.trace_nonneg
  rw [Matrix.trace_sub, Complex.sub_re, Φ.apply_trace] at htr
  have hΦsub : (Φ.applyDensity ρ).mat - (Φ.applyDensity σ).mat = Φ.apply Δ := by
    simp [KrausChannel.applyDensity, Δ, Φ.apply_sub]
  unfold chi2Divergence
  rw [hΦsub]
  change ((Φ.apply Δ * (Φ.apply σ.mat)⁻¹ * Φ.apply Δ)).trace.re ≤ (Δ * σ.mat⁻¹ * Δ).trace.re
  linarith

theorem sum_single_quadForm {n : Type*} [Fintype n] [DecidableEq n]
    (M A₁ A₂ : Matrix n n ℂ) :
    ∑ i : n, star (A₁ *ᵥ Pi.single i (1 : ℂ)) ⬝ᵥ (M *ᵥ (A₂ *ᵥ Pi.single i 1)) =
      (A₁ᴴ * M * A₂).trace := by
  have hterm : ∀ i : n,
      star (A₁ *ᵥ Pi.single i (1 : ℂ)) ⬝ᵥ (M *ᵥ (A₂ *ᵥ Pi.single i 1)) =
        (A₁ᴴ * M * A₂) i i := fun i => by
    calc
      star (A₁ *ᵥ Pi.single i (1 : ℂ)) ⬝ᵥ (M *ᵥ (A₂ *ᵥ Pi.single i 1))
          = (star (Pi.single i (1 : ℂ)) ᵥ* A₁ᴴ) ⬝ᵥ ((M * A₂) *ᵥ Pi.single i 1) := by
        rw [Matrix.star_mulVec, Matrix.mulVec_mulVec]
      _ = star (Pi.single i (1 : ℂ)) ⬝ᵥ (A₁ᴴ *ᵥ ((M * A₂) *ᵥ Pi.single i 1)) :=
        (Matrix.dotProduct_mulVec _ _ _).symm
      _ = star (Pi.single i (1 : ℂ)) ⬝ᵥ ((A₁ᴴ * M * A₂) *ᵥ Pi.single i 1) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (A₁ᴴ * M * A₂) i i := by
        simp [dotProduct, Matrix.mulVec_single, Pi.single_apply]
  simp_rw [hterm]
  rfl

/-- **Quantum `χ²₁`-Pinsker Bound (`traceNorm_sq_le_chi2`):**
`(‖ρ - σ‖₁)^2 ≤ χ²₁(ρ, σ)` for every `SpectralWitness (ρ - σ)` and `IsPosDef σ.mat`. -/
theorem traceNorm_sq_le_chi2 {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) (hσ : IsPosDef σ.mat)
    (w : SpectralWitness (ρ.mat - σ.mat)) :
    (traceNormSplit (ρ.mat - σ.mat)) ^ 2 ≤ chi2Divergence ρ σ hσ := by
  let Δ : Matrix n n ℂ := ρ.mat - σ.mat
  have hΔ : Δᴴ = Δ := (ρ.sub_isHermitian σ).eq
  let J : Matrix n n ℂ := w.signInvolution
  have hJh : Jᴴ = J := w.signInvolution_isHermitian.eq
  have hJsq : J * J = 1 := w.signInvolution_sq
  have hBlock : IsPosSemidef (Matrix.fromBlocks (Δ * σ.mat⁻¹ * Δ) Δ Δ σ.mat) := by
    simpa [hΔ] using fromBlocks_schur_factor_isPosSemidef Δ hσ
  have hJΔ_tr : (J * Δ).trace.re = traceNormSplit Δ := by
    rw [spectral_traceNormSplit w]
    have hJX : J * Δ = w.funcApply abs := by
      calc
        J * Δ = w.funcApply (fun x => if 0 ≤ x then 1 else -1) * w.funcApply id := by
          rw [w.funcApply_id]; rfl
        _ = w.funcApply (fun x => (if 0 ≤ x then 1 else -1) * id x) := w.funcApply_mul _ _
        _ = w.funcApply abs := by
          simp only [SpectralWitness.funcApply]
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, id_eq, Complex.ofReal_inj]
            by_cases h : 0 ≤ w.eigs i
            · simp [h, abs_of_nonneg h]
            · simp [h, abs_of_neg (lt_of_not_ge h)]
          · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hJX, w.trace_funcApply, Complex.re_sum]
    simp
  have hPoly : ∀ t : ℝ, 0 ≤ chi2Divergence ρ σ hσ + 2 * t * traceNormSplit Δ + t ^ 2 := by
    intro t
    let v : n → n ⊕ n → ℂ := fun i =>
      Sum.elim (Pi.single i (1 : ℂ)) ((t : ℂ) • (J *ᵥ Pi.single i (1 : ℂ)))
    have hQuad_sum : 0 ≤ ∑ i : n, (star (v i) ⬝ᵥ (Matrix.fromBlocks (Δ * σ.mat⁻¹ * Δ) Δ Δ σ.mat *ᵥ v i)).re :=
      Finset.sum_nonneg fun i _ => hBlock.2 (v i)
    have hEval : ∀ i : n,
        star (v i) ⬝ᵥ (Matrix.fromBlocks (Δ * σ.mat⁻¹ * Δ) Δ Δ σ.mat *ᵥ v i) =
          star ((1 : Matrix n n ℂ) *ᵥ Pi.single i (1 : ℂ)) ⬝ᵥ
            ((Δ * σ.mat⁻¹ * Δ) *ᵥ ((1 : Matrix n n ℂ) *ᵥ Pi.single i 1)) +
          (t : ℂ) * (star ((1 : Matrix n n ℂ) *ᵥ Pi.single i (1 : ℂ)) ⬝ᵥ
            (Δ *ᵥ (J *ᵥ Pi.single i 1))) +
          (t : ℂ) * (star (J *ᵥ Pi.single i (1 : ℂ)) ⬝ᵥ
            (Δ *ᵥ ((1 : Matrix n n ℂ) *ᵥ Pi.single i 1))) +
          ((t * t : ℝ) : ℂ) * (star (J *ᵥ Pi.single i (1 : ℂ)) ⬝ᵥ
            (σ.mat *ᵥ (J *ᵥ Pi.single i 1))) := fun i => by
      have hv_mul : Matrix.fromBlocks (Δ * σ.mat⁻¹ * Δ) Δ Δ σ.mat *ᵥ v i =
          Sum.elim ((Δ * σ.mat⁻¹ * Δ) *ᵥ Pi.single i 1 + (t : ℂ) • (Δ *ᵥ (J *ᵥ Pi.single i 1)))
            (Δ *ᵥ Pi.single i 1 + (t : ℂ) • (σ.mat *ᵥ (J *ᵥ Pi.single i 1))) := by
        ext x
        rcases x with a | a <;>
          simp only [v, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
            Matrix.fromBlocks_apply₂₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        · refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun b _ => by ring)
        · refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun b _ => by ring)
      have hstar_v : star (v i) = Sum.elim (star (Pi.single i (1 : ℂ)))
          ((t : ℂ) • star (J *ᵥ Pi.single i (1 : ℂ))) := by
        ext x
        rcases x with a | a
        · by_cases ha : a = i <;> simp [v, ha]
        · simp [v]
      rw [hv_mul, hstar_v, Matrix.dotProduct_block]
      change (star (Pi.single i (1 : ℂ))) ⬝ᵥ ((Δ * σ.mat⁻¹ * Δ) *ᵥ Pi.single i 1 + (t : ℂ) • (Δ *ᵥ (J *ᵥ Pi.single i 1))) +
        ((t : ℂ) • star (J *ᵥ Pi.single i (1 : ℂ))) ⬝ᵥ (Δ *ᵥ Pi.single i 1 + (t : ℂ) • (σ.mat *ᵥ (J *ᵥ Pi.single i 1))) = _
      simp only [dotProduct_add, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, Matrix.one_mulVec, Complex.ofReal_mul]
      ring
    simp_rw [← Complex.re_sum, hEval, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_single_quadForm] at hQuad_sum
    have hΔJ : (1ᴴ * Δ * J).trace = (J * Δ).trace := by
      simp [Matrix.trace_mul_comm Δ J]
    have hJΔ : (Jᴴ * Δ * 1).trace = (J * Δ).trace := by simp [hJh]
    have hJσJ : (Jᴴ * σ.mat * J).trace = 1 := by
      rw [hJh, Matrix.trace_mul_comm (J * σ.mat) J, ← Matrix.mul_assoc, hJsq, Matrix.one_mul,
        σ.trace_one]
    have h11 : (1ᴴ * (Δ * σ.mat⁻¹ * Δ)).trace.re = chi2Divergence ρ σ hσ := by
      simp [chi2Divergence, Δ]
    rw [hΔJ, hJΔ, hJσJ] at hQuad_sum
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, mul_one] at hQuad_sum
    rw [h11, hJΔ_tr] at hQuad_sum
    linarith [hQuad_sum]
  have hPl := hPoly (-traceNormSplit Δ)
  linarith

theorem four_mul_traceDist_sq_le_chi2 {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) (hσ : IsPosDef σ.mat)
    (w : SpectralWitness (ρ.mat - σ.mat)) :
    4 * (traceDist ρ σ) ^ 2 ≤ chi2Divergence ρ σ hσ := by
  have h := traceNorm_sq_le_chi2 ρ σ hσ w
  have htd : (traceNormSplit (ρ.mat - σ.mat)) ^ 2 = 4 * (traceDist ρ σ) ^ 2 := by
    unfold traceDist; ring
  linarith

/-- **Continuous Operator Turning-Margin Certification (`continuous_chi2_headroom_margin`):**
Continuous operator-algebraic structural analogue of `Becoming.PacedStock.slack_certifies_fine_kernel`:
for any bounded Hermitian observable `A` (`IsPosSemidef (1 - A * A)`),
`|Tr(A ρ) - Tr(A σ)| ≤ √(χ²₁(ρ, σ))`, so `χ²₁(ρ, σ) < margin²` certifies that `ρ` remains strictly
inside the viability threshold whenever `thr + margin ≤ Tr(A σ)`. -/
theorem continuous_chi2_headroom_margin {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) (hσ : IsPosDef σ.mat)
    (w : SpectralWitness (ρ.mat - σ.mat))
    {A : Matrix n n ℂ} (hA : IsHermitian A) (hBound : IsPosSemidef (1 - A * A)) :
    |(A * ρ.mat).trace.re - (A * σ.mat).trace.re| ≤ Real.sqrt (chi2Divergence ρ σ hσ) ∧
    (∀ margin : ℝ, 0 ≤ margin → chi2Divergence ρ σ hσ ≤ margin ^ 2 →
      |(A * ρ.mat).trace.re - (A * σ.mat).trace.re| ≤ margin) ∧
    (∀ margin thr : ℝ, 0 ≤ margin → chi2Divergence ρ σ hσ < margin ^ 2 →
      thr + margin ≤ (A * σ.mat).trace.re → thr < (A * ρ.mat).trace.re) := by
  have hObs : |(A * ρ.mat).trace.re - (A * σ.mat).trace.re| ≤ traceNormSplit (ρ.mat - σ.mat) := by
    have h := abs_trace_mul_sub_le_traceNormSplit hA hBound ρ σ
    rwa [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h
  have hChi : traceNormSplit (ρ.mat - σ.mat) ≤ Real.sqrt (chi2Divergence ρ σ hσ) := by
    have hsq := traceNorm_sq_le_chi2 ρ σ hσ w
    exact (Real.sqrt_sq (traceNormSplit_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt hsq)
  refine ⟨hObs.trans hChi, ?_, ?_⟩
  · intro margin hm hle
    have hrt : Real.sqrt (chi2Divergence ρ σ hσ) ≤ margin := by
      calc
        Real.sqrt (chi2Divergence ρ σ hσ) ≤ Real.sqrt (margin ^ 2) := Real.sqrt_le_sqrt hle
        _ = margin := Real.sqrt_sq hm
    exact (hObs.trans hChi).trans hrt
  · intro margin thr hm hlt hsafe
    have hrt : Real.sqrt (chi2Divergence ρ σ hσ) < margin := by
      calc
        Real.sqrt (chi2Divergence ρ σ hσ) < Real.sqrt (margin ^ 2) :=
          Real.sqrt_lt_sqrt (chi2Divergence_nonneg ρ σ hσ) hlt
        _ = margin := Real.sqrt_sq hm
    have hdiff := (hObs.trans hChi).trans_lt hrt
    linarith [neg_abs_le ((A * ρ.mat).trace.re - (A * σ.mat).trace.re)]

/-- Generalized Schur-complement factor `fromBlocks (B D⁺ Bᴴ) B Bᴴ D` is PSD whenever `D` is PSD
and `B` is supported inside `supp(D)` (`B * supportProj wD = B`). -/
theorem fromBlocks_pinv_schur_factor_isPosSemidef {l m : Type*} [Fintype l] [DecidableEq l]
    [Fintype m] [DecidableEq m] (B : Matrix l m ℂ) {D : Matrix m m ℂ}
    (hD : IsPosSemidef D) (wD : SpectralWitness D) (hB : B * supportProj wD = B) :
    IsPosSemidef (Matrix.fromBlocks (B * pinvPos wD * Bᴴ) B Bᴴ D) := by
  let L : Matrix (l ⊕ m) (m ⊕ m) ℂ :=
    Matrix.fromBlocks (B * pinvSqrtPos wD) (0 : Matrix l m ℂ) (sqrtPos wD) (0 : Matrix m m ℂ)
  have hEq : Matrix.fromBlocks (B * pinvPos wD * Bᴴ) B Bᴴ D = L * Lᴴ := by
    simp only [L, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply]
    have h11 : (B * pinvSqrtPos wD) * (B * pinvSqrtPos wD)ᴴ + (0 : Matrix l m ℂ) * (0 : Matrix m l ℂ) =
        B * pinvPos wD * Bᴴ := by
      rw [Matrix.mul_zero, add_zero, Matrix.conjTranspose_mul, (pinvSqrtPos_isHermitian wD).eq]
      calc
        B * pinvSqrtPos wD * (pinvSqrtPos wD * Bᴴ)
            = B * (pinvSqrtPos wD * pinvSqrtPos wD) * Bᴴ := by simp only [Matrix.mul_assoc]
        _ = B * pinvPos wD * Bᴴ := by rw [pinvSqrtPos_sq wD]
    have h12 : (B * pinvSqrtPos wD) * (sqrtPos wD)ᴴ + (0 : Matrix l m ℂ) * (0 : Matrix m m ℂ) = B := by
      rw [Matrix.mul_zero, add_zero, (sqrtPos_isHermitian wD).eq, Matrix.mul_assoc,
        pinvSqrtPos_mul_sqrtPos wD, hB]
    have h21 : sqrtPos wD * (B * pinvSqrtPos wD)ᴴ + (0 : Matrix m m ℂ) * (0 : Matrix m l ℂ) = Bᴴ := by
      rw [Matrix.mul_zero, add_zero, Matrix.conjTranspose_mul, (pinvSqrtPos_isHermitian wD).eq,
        ← Matrix.mul_assoc, sqrtPos_mul_pinvSqrtPos wD]
      have hBadj := congrArg Matrix.conjTranspose hB
      simpa [Matrix.conjTranspose_mul, (supportProj_isHermitian wD).eq] using hBadj
    have h22 : sqrtPos wD * (sqrtPos wD)ᴴ + (0 : Matrix m m ℂ) * (0 : Matrix m m ℂ) = D := by
      rw [Matrix.mul_zero, add_zero, (sqrtPos_isHermitian wD).eq, sqrtPos_sq wD hD]
    rw [h11, h12, h21, h22]
  rw [hEq]
  exact IsPosSemidef.gram_left L

/-- Generalized Schur-complement projection: if `fromBlocks A B Bᴴ D` is PSD with `D` PSD and
`B * supportProj wD = B`, then `A - B * D⁺ * Bᴴ` is PSD. -/
theorem fromBlocks_isPosSemidef_sub_pinv_schur {l m : Type*} [Fintype l] [DecidableEq l]
    [Fintype m] [DecidableEq m] {A : Matrix l l ℂ} {B : Matrix l m ℂ} {D : Matrix m m ℂ}
    (hD : IsPosSemidef D) (wD : SpectralWitness D) (hB : B * supportProj wD = B)
    (hBlock : IsPosSemidef (Matrix.fromBlocks A B Bᴴ D)) :
    IsPosSemidef (A - B * pinvPos wD * Bᴴ) := by
  let X : Matrix (l ⊕ m) (l ⊕ m) ℂ :=
    Matrix.fromBlocks (1 : Matrix l l ℂ) (-(B * pinvPos wD)) 0 (1 : Matrix m m ℂ)
  have hCong : IsPosSemidef (X * Matrix.fromBlocks A B Bᴴ D * Xᴴ) := hBlock.conj_right X
  have h11 : (X * Matrix.fromBlocks A B Bᴴ D * Xᴴ).toBlocks₁₁ = A - B * pinvPos wD * Bᴴ := by
    have hStep1 : X * Matrix.fromBlocks A B Bᴴ D =
        Matrix.fromBlocks (A - B * pinvPos wD * Bᴴ) (0 : Matrix l m ℂ) Bᴴ D := by
      dsimp only [X]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Matrix.one_mul, Matrix.neg_mul, Matrix.mul_assoc, ← sub_eq_add_neg]
      · rw [Matrix.one_mul, Matrix.neg_mul, Matrix.mul_assoc, pinvPos_mul_self wD hD, hB,
          add_neg_cancel]
      · rw [Matrix.zero_mul, Matrix.one_mul, zero_add]
      · rw [Matrix.zero_mul, Matrix.one_mul, zero_add]
    rw [hStep1, Matrix.fromBlocks_conjTranspose]
    simp only [Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply,
      Matrix.toBlocks_fromBlocks₁₁, Matrix.mul_one, Matrix.zero_mul, add_zero]
  rw [← h11]
  exact hCong.toBlocks₁₁

/-- Generalized quantum `χ²₁`-divergence `Tr((ρ - σ) σ⁺ (ρ - σ))` using the spectral
pseudoinverse `σ⁺` (matches `chi2Divergence` whenever `IsPosDef σ.mat`, and remains
well-behaved for arbitrary rank-deficient `SupportSub ρ.mat σ.mat`). -/
noncomputable def chi2SupportDivergence {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) : ℝ :=
  ((ρ.mat - σ.mat) * pinvOfHermitian σ.isHermitian * (ρ.mat - σ.mat)).trace.re

theorem chi2SupportDivergence_eq_chi2Divergence {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) (hσ : IsPosDef σ.mat) :
    chi2SupportDivergence ρ σ = chi2Divergence ρ σ hσ := by
  unfold chi2SupportDivergence chi2Divergence
  rw [pinvOfHermitian_eq_inv hσ]

theorem chi2SupportDivergence_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) :
    0 ≤ chi2SupportDivergence ρ σ := by
  unfold chi2SupportDivergence
  have hΔ := (ρ.sub_isHermitian σ).eq
  have hPSD : IsPosSemidef ((ρ.mat - σ.mat) * pinvOfHermitian σ.isHermitian * (ρ.mat - σ.mat)) := by
    rw [show (ρ.mat - σ.mat) * pinvOfHermitian σ.isHermitian * (ρ.mat - σ.mat) =
        (ρ.mat - σ.mat)ᴴ * pinvOfHermitian σ.isHermitian * (ρ.mat - σ.mat) by rw [hΔ]]
    exact (pinvOfHermitian_psd σ.isHermitian).conj (ρ.mat - σ.mat)
  exact hPSD.trace_nonneg

theorem sub_mul_supportProj_eq_self_of_supportSub {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) (hsupp : SupportSub ρ.mat σ.mat) (wσ : SpectralWitness σ.mat) :
    (ρ.mat - σ.mat) * supportProj wσ = ρ.mat - σ.mat := by
  rw [Matrix.sub_mul,
    mul_supportProj_eq_self_of_supportSub ρ.psd σ.psd hsupp wσ,
    self_mul_supportProj wσ σ.psd]

/-- **Generalized Data-Processing Inequality for Quantum `χ²₁`-Divergence (`chi2Support_data_processing`):**
Holds for all rank-deficient `ρ, σ` satisfying `SupportSub ρ.mat σ.mat` with zero `IsPosDef` requirement. -/
theorem chi2Support_data_processing {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) (ρ σ : DensityState m) (hsupp : SupportSub ρ.mat σ.mat) :
    chi2SupportDivergence (Φ.applyDensity ρ) (Φ.applyDensity σ) ≤ chi2SupportDivergence ρ σ := by
  let wσ := SpectralWitness.ofHermitian σ.isHermitian
  let wτ := SpectralWitness.ofHermitian (Φ.applyDensity σ).isHermitian
  let Δ : Matrix m m ℂ := ρ.mat - σ.mat
  have hΔ : Δᴴ = Δ := (ρ.sub_isHermitian σ).eq
  have hΔ_supp : Δ * supportProj wσ = Δ := sub_mul_supportProj_eq_self_of_supportSub ρ σ hsupp wσ
  have hBlock : IsPosSemidef (Matrix.fromBlocks (Δ * pinvPos wσ * Δ) Δ Δ σ.mat) := by
    simpa [hΔ] using fromBlocks_pinv_schur_factor_isPosSemidef Δ σ.psd wσ hΔ_supp
  have hAppBlock : IsPosSemidef
      (Matrix.fromBlocks (Φ.apply (Δ * pinvPos wσ * Δ)) (Φ.apply Δ) (Φ.apply Δ) (Φ.apply σ.mat)) :=
    Φ.apply_fromBlocks_isPosSemidef hBlock
  have hΦΔ : (Φ.apply Δ)ᴴ = Φ.apply Δ := (Φ.apply_isHermitian (ρ.sub_isHermitian σ)).eq
  have hsuppΦ : SupportSub (Φ.applyDensity ρ).mat (Φ.applyDensity σ).mat :=
    supportSub_kraus_apply Φ σ.psd hsupp
  have hΦΔ_supp : Φ.apply Δ * supportProj wτ = Φ.apply Δ := by
    have h := sub_mul_supportProj_eq_self_of_supportSub (Φ.applyDensity ρ) (Φ.applyDensity σ) hsuppΦ wτ
    simpa [KrausChannel.applyDensity, Φ.apply_sub, Δ] using h
  have hSchur : IsPosSemidef
      (Φ.apply (Δ * pinvPos wσ * Δ) - Φ.apply Δ * pinvPos wτ * Φ.apply Δ) := by
    have h := fromBlocks_isPosSemidef_sub_pinv_schur (Φ.applyDensity σ).psd wτ hΦΔ_supp
      (by simpa [hΦΔ, KrausChannel.applyDensity] using hAppBlock)
    simpa [hΦΔ] using h
  have htr : 0 ≤ (Φ.apply (Δ * pinvPos wσ * Δ) - Φ.apply Δ * pinvPos wτ * Φ.apply Δ).trace.re :=
    hSchur.trace_nonneg
  rw [Matrix.trace_sub, Complex.sub_re, Φ.apply_trace] at htr
  have hΦsub : (Φ.applyDensity ρ).mat - (Φ.applyDensity σ).mat = Φ.apply Δ := by
    simp [KrausChannel.applyDensity, Δ, Φ.apply_sub]
  unfold chi2SupportDivergence
  rw [hΦsub, pinvOfHermitian_eq_pinvPos _ wτ, pinvOfHermitian_eq_pinvPos _ wσ]
  change ((Φ.apply Δ * pinvPos wτ * Φ.apply Δ)).trace.re ≤ (Δ * pinvPos wσ * Δ).trace.re
  linarith

/-- **Generalized Quantum `χ²₁`-Pinsker Bound (`traceNorm_sq_le_chi2Support`):**
`(‖ρ - σ‖₁)^2 ≤ χ²₁⁺(ρ, σ)` for arbitrary rank-deficient `ρ, σ` with `SupportSub ρ.mat σ.mat`. -/
theorem traceNorm_sq_le_chi2Support {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) (hsupp : SupportSub ρ.mat σ.mat)
    (w : SpectralWitness (ρ.mat - σ.mat)) :
    (traceNormSplit (ρ.mat - σ.mat)) ^ 2 ≤ chi2SupportDivergence ρ σ := by
  let wσ := SpectralWitness.ofHermitian σ.isHermitian
  let Δ : Matrix n n ℂ := ρ.mat - σ.mat
  have hΔ : Δᴴ = Δ := (ρ.sub_isHermitian σ).eq
  let J : Matrix n n ℂ := w.signInvolution
  have hJh : Jᴴ = J := w.signInvolution_isHermitian.eq
  have hJsq : J * J = 1 := w.signInvolution_sq
  have hΔ_supp : Δ * supportProj wσ = Δ := sub_mul_supportProj_eq_self_of_supportSub ρ σ hsupp wσ
  have hBlock : IsPosSemidef (Matrix.fromBlocks (Δ * pinvPos wσ * Δ) Δ Δ σ.mat) := by
    simpa [hΔ] using fromBlocks_pinv_schur_factor_isPosSemidef Δ σ.psd wσ hΔ_supp
  have hJΔ_tr : (J * Δ).trace.re = traceNormSplit Δ := by
    rw [spectral_traceNormSplit w]
    have hJX : J * Δ = w.funcApply abs := by
      calc
        J * Δ = w.funcApply (fun x => if 0 ≤ x then 1 else -1) * w.funcApply id := by
          rw [w.funcApply_id]; rfl
        _ = w.funcApply (fun x => (if 0 ≤ x then 1 else -1) * id x) := w.funcApply_mul _ _
        _ = w.funcApply abs := by
          simp only [SpectralWitness.funcApply]
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, id_eq, Complex.ofReal_inj]
            by_cases h : 0 ≤ w.eigs i
            · simp [h, abs_of_nonneg h]
            · simp [h, abs_of_neg (lt_of_not_ge h)]
          · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hJX, w.trace_funcApply, Complex.re_sum]
    simp
  have hPoly : ∀ t : ℝ, 0 ≤ chi2SupportDivergence ρ σ + 2 * t * traceNormSplit Δ + t ^ 2 := by
    intro t
    let v : n → n ⊕ n → ℂ := fun i =>
      Sum.elim (Pi.single i (1 : ℂ)) ((t : ℂ) • (J *ᵥ Pi.single i (1 : ℂ)))
    have hQuad_sum : 0 ≤ ∑ i : n,
        (star (v i) ⬝ᵥ (Matrix.fromBlocks (Δ * pinvPos wσ * Δ) Δ Δ σ.mat *ᵥ v i)).re :=
      Finset.sum_nonneg fun i _ => hBlock.2 (v i)
    have hEval : ∀ i : n,
        star (v i) ⬝ᵥ (Matrix.fromBlocks (Δ * pinvPos wσ * Δ) Δ Δ σ.mat *ᵥ v i) =
          star ((1 : Matrix n n ℂ) *ᵥ Pi.single i (1 : ℂ)) ⬝ᵥ
            ((Δ * pinvPos wσ * Δ) *ᵥ ((1 : Matrix n n ℂ) *ᵥ Pi.single i 1)) +
          (t : ℂ) * (star ((1 : Matrix n n ℂ) *ᵥ Pi.single i (1 : ℂ)) ⬝ᵥ
            (Δ *ᵥ (J *ᵥ Pi.single i 1))) +
          (t : ℂ) * (star (J *ᵥ Pi.single i (1 : ℂ)) ⬝ᵥ
            (Δ *ᵥ ((1 : Matrix n n ℂ) *ᵥ Pi.single i 1))) +
          ((t * t : ℝ) : ℂ) * (star (J *ᵥ Pi.single i (1 : ℂ)) ⬝ᵥ
            (σ.mat *ᵥ (J *ᵥ Pi.single i 1))) := fun i => by
      have hv_mul : Matrix.fromBlocks (Δ * pinvPos wσ * Δ) Δ Δ σ.mat *ᵥ v i =
          Sum.elim ((Δ * pinvPos wσ * Δ) *ᵥ Pi.single i 1 + (t : ℂ) • (Δ *ᵥ (J *ᵥ Pi.single i 1)))
            (Δ *ᵥ Pi.single i 1 + (t : ℂ) • (σ.mat *ᵥ (J *ᵥ Pi.single i 1))) := by
        ext x
        rcases x with a | a <;>
          simp only [v, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
            Matrix.fromBlocks_apply₂₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        · refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun b _ => by ring)
        · refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun b _ => by ring)
      have hstar_v : star (v i) = Sum.elim (star (Pi.single i (1 : ℂ)))
          ((t : ℂ) • star (J *ᵥ Pi.single i (1 : ℂ))) := by
        ext x
        rcases x with a | a
        · by_cases ha : a = i <;> simp [v, ha]
        · simp [v]
      rw [hv_mul, hstar_v, Matrix.dotProduct_block]
      change (star (Pi.single i (1 : ℂ))) ⬝ᵥ
          ((Δ * pinvPos wσ * Δ) *ᵥ Pi.single i 1 + (t : ℂ) • (Δ *ᵥ (J *ᵥ Pi.single i 1))) +
        ((t : ℂ) • star (J *ᵥ Pi.single i (1 : ℂ))) ⬝ᵥ
          (Δ *ᵥ Pi.single i 1 + (t : ℂ) • (σ.mat *ᵥ (J *ᵥ Pi.single i 1))) = _
      simp only [dotProduct_add, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, Matrix.one_mulVec, Complex.ofReal_mul]
      ring
    simp_rw [← Complex.re_sum, hEval, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_single_quadForm] at hQuad_sum
    have hΔJ : (1ᴴ * Δ * J).trace = (J * Δ).trace := by
      simp [Matrix.trace_mul_comm Δ J]
    have hJΔ : (Jᴴ * Δ * 1).trace = (J * Δ).trace := by simp [hJh]
    have hJσJ : (Jᴴ * σ.mat * J).trace = 1 := by
      rw [hJh, Matrix.trace_mul_comm (J * σ.mat) J, ← Matrix.mul_assoc, hJsq, Matrix.one_mul,
        σ.trace_one]
    have h11 : (1ᴴ * (Δ * pinvPos wσ * Δ)).trace.re = chi2SupportDivergence ρ σ := by
      simp [chi2SupportDivergence, pinvOfHermitian_eq_pinvPos _ wσ, Δ]
    rw [hΔJ, hJΔ, hJσJ] at hQuad_sum
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, mul_one] at hQuad_sum
    rw [h11, hJΔ_tr] at hQuad_sum
    linarith [hQuad_sum]
  have hPl := hPoly (-traceNormSplit Δ)
  linarith

theorem four_mul_traceDist_sq_le_chi2Support {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) (hsupp : SupportSub ρ.mat σ.mat)
    (w : SpectralWitness (ρ.mat - σ.mat)) :
    4 * (traceDist ρ σ) ^ 2 ≤ chi2SupportDivergence ρ σ := by
  have h := traceNorm_sq_le_chi2Support ρ σ hsupp w
  have htd : (traceNormSplit (ρ.mat - σ.mat)) ^ 2 = 4 * (traceDist ρ σ) ^ 2 := by
    unfold traceDist; ring
  linarith

/-- Generalized turning-margin certification via `chi2SupportDivergence` for arbitrary
rank-deficient pairs satisfying `SupportSub ρ.mat σ.mat`. -/
theorem continuous_chi2Support_headroom_margin {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) (hsupp : SupportSub ρ.mat σ.mat)
    (w : SpectralWitness (ρ.mat - σ.mat))
    {A : Matrix n n ℂ} (hA : IsHermitian A) (hBound : IsPosSemidef (1 - A * A)) :
    |(A * ρ.mat).trace.re - (A * σ.mat).trace.re| ≤ Real.sqrt (chi2SupportDivergence ρ σ) ∧
    (∀ margin : ℝ, 0 ≤ margin → chi2SupportDivergence ρ σ ≤ margin ^ 2 →
      |(A * ρ.mat).trace.re - (A * σ.mat).trace.re| ≤ margin) ∧
    (∀ margin thr : ℝ, 0 ≤ margin → chi2SupportDivergence ρ σ < margin ^ 2 →
      thr + margin ≤ (A * σ.mat).trace.re → thr < (A * ρ.mat).trace.re) := by
  have hObs : |(A * ρ.mat).trace.re - (A * σ.mat).trace.re| ≤ traceNormSplit (ρ.mat - σ.mat) := by
    have h := abs_trace_mul_sub_le_traceNormSplit hA hBound ρ σ
    rwa [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h
  have hChi : traceNormSplit (ρ.mat - σ.mat) ≤ Real.sqrt (chi2SupportDivergence ρ σ) := by
    have hsq := traceNorm_sq_le_chi2Support ρ σ hsupp w
    exact (Real.sqrt_sq (traceNormSplit_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt hsq)
  refine ⟨hObs.trans hChi, ?_, ?_⟩
  · intro margin hm hle
    have hrt : Real.sqrt (chi2SupportDivergence ρ σ) ≤ margin := by
      calc
        Real.sqrt (chi2SupportDivergence ρ σ) ≤ Real.sqrt (margin ^ 2) := Real.sqrt_le_sqrt hle
        _ = margin := Real.sqrt_sq hm
    exact (hObs.trans hChi).trans hrt
  · intro margin thr hm hlt hsafe
    have hrt : Real.sqrt (chi2SupportDivergence ρ σ) < margin := by
      calc
        Real.sqrt (chi2SupportDivergence ρ σ) < Real.sqrt (margin ^ 2) :=
          Real.sqrt_lt_sqrt (chi2SupportDivergence_nonneg ρ σ) hlt
        _ = margin := Real.sqrt_sq hm
    have hdiff := (hObs.trans hChi).trans_lt hrt
    linarith [neg_abs_le ((A * ρ.mat).trace.re - (A * σ.mat).trace.re)]

/-! ## Section 4: Proposition 4D — Classical Bayes–Petz KL + Pinsker -/

/-- Classical Kullback–Leibler divergence `∑ u, p(u) log(p(u) / q(u))` on finite distributions. -/
noncomputable def klDiv {U : Type*} [Fintype U]
    (p q : ObservationalFidelity.FinDist U) : ℝ :=
  ∑ u : U, if p.w u = 0 then 0 else p.w u * Real.log (p.w u / q.w u)

theorem klDiv_nonneg {U : Type*} [Fintype U]
    (p q : ObservationalFidelity.FinDist U)
    (hac : ∀ u, 0 < p.w u → 0 < q.w u) :
    0 ≤ klDiv p q := by
  have hterm : ∀ u : U,
      p.w u - q.w u ≤ if p.w u = 0 then 0 else p.w u * Real.log (p.w u / q.w u) := fun u => by
    by_cases hp0 : p.w u = 0
    · rw [if_pos hp0, hp0, zero_sub]
      linarith [q.nonneg u]
    · rw [if_neg hp0]
      have hp_pos : 0 < p.w u := lt_of_le_of_ne (p.nonneg u) (Ne.symm hp0)
      have hq_pos : 0 < q.w u := hac u hp_pos
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      have hneg : Real.log (p.w u / q.w u) = -Real.log (q.w u / p.w u) := by
        rw [Real.log_div (ne_of_gt hp_pos) (ne_of_gt hq_pos),
          Real.log_div (ne_of_gt hq_pos) (ne_of_gt hp_pos)]
        ring
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hp_pos)
      have h1 : p.w u * (q.w u / p.w u - 1) = q.w u - p.w u := by
        field_simp [ne_of_gt hp_pos]
      rw [h1] at hmul
      rw [hneg]
      linarith [hmul]
  have hsum : ∑ u : U, (p.w u - q.w u) ≤ klDiv p q :=
    Finset.sum_le_sum fun u _ => hterm u
  rw [Finset.sum_sub_distrib, p.sum_eq_one, q.sum_eq_one, sub_self] at hsum
  exact hsum

theorem klDiv_eq_zero_iff {U : Type*} [Fintype U]
    (p q : ObservationalFidelity.FinDist U)
    (hac : ∀ u, 0 < p.w u → 0 < q.w u) :
    klDiv p q = 0 ↔ p = q := by
  constructor
  · intro hkl
    have hdiff_nonneg : ∀ u : U,
        0 ≤ (if p.w u = 0 then 0 else p.w u * Real.log (p.w u / q.w u)) - (p.w u - q.w u) := fun u => by
      by_cases hp0 : p.w u = 0
      · rw [if_pos hp0, hp0, zero_sub, zero_sub, neg_neg]; exact q.nonneg u
      · rw [if_neg hp0]
        have hp_pos : 0 < p.w u := lt_of_le_of_ne (p.nonneg u) (Ne.symm hp0)
        have hq_pos : 0 < q.w u := hac u hp_pos
        have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
        have hneg : Real.log (p.w u / q.w u) = -Real.log (q.w u / p.w u) := by
          rw [Real.log_div (ne_of_gt hp_pos) (ne_of_gt hq_pos),
            Real.log_div (ne_of_gt hq_pos) (ne_of_gt hp_pos)]
          ring
        have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hp_pos)
        have h1 : p.w u * (q.w u / p.w u - 1) = q.w u - p.w u := by
          field_simp [ne_of_gt hp_pos]
        rw [h1] at hmul
        rw [hneg]
        linarith
    have hsum_zero : ∑ u : U,
        ((if p.w u = 0 then 0 else p.w u * Real.log (p.w u / q.w u)) - (p.w u - q.w u)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, p.sum_eq_one, q.sum_eq_one, sub_self, sub_zero]
      exact hkl
    have heach := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hdiff_nonneg u).mp hsum_zero
    refine ObservationalFidelity.FinDist.ext fun u => ?_
    have hu := sub_eq_zero.mp (heach u (Finset.mem_univ u))
    by_cases hp0 : p.w u = 0
    · rw [if_pos hp0, hp0, zero_sub] at hu
      linarith
    · rw [if_neg hp0] at hu
      have hp_pos : 0 < p.w u := lt_of_le_of_ne (p.nonneg u) (Ne.symm hp0)
      have hq_pos : 0 < q.w u := hac u hp_pos
      have hdiv_eq : q.w u / p.w u = 1 := by
        by_contra hne
        have hlt := Real.log_lt_sub_one_of_pos (div_pos hq_pos hp_pos) hne
        have hneg : Real.log (p.w u / q.w u) = -Real.log (q.w u / p.w u) := by
          rw [Real.log_div (ne_of_gt hp_pos) (ne_of_gt hq_pos),
            Real.log_div (ne_of_gt hq_pos) (ne_of_gt hp_pos)]
          ring
        have hmul := mul_lt_mul_of_pos_left hlt hp_pos
        have h1 : p.w u * (q.w u / p.w u - 1) = q.w u - p.w u := by
          field_simp [ne_of_gt hp_pos]
        rw [h1] at hmul
        rw [hneg] at hu
        linarith
      exact ((div_eq_one_iff_eq (ne_of_gt hp_pos)).mp hdiv_eq).symm
  · intro heq
    subst heq
    unfold klDiv
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with hp0
    · rfl
    · rw [div_self hp0, Real.log_one, mul_zero]

/-- Log-sum inequality on any `Finset U` via `Real.convexOn_mul_log.map_sum_le`. -/
theorem log_sum_ineq {U : Type*} (s : Finset U) (p q : U → ℝ)
    (hp : ∀ u ∈ s, 0 ≤ p u) (hq : ∀ u ∈ s, 0 ≤ q u)
    (hac : ∀ u ∈ s, 0 < p u → 0 < q u)
    (hQ : 0 < ∑ u ∈ s, q u) :
    (if (∑ u ∈ s, p u) = 0 then 0
      else (∑ u ∈ s, p u) * Real.log ((∑ u ∈ s, p u) / (∑ u ∈ s, q u))) ≤
      ∑ u ∈ s, (if p u = 0 then 0 else p u * Real.log (p u / q u)) := by
  let P : ℝ := ∑ u ∈ s, p u
  let Q : ℝ := ∑ u ∈ s, q u
  change (if P = 0 then 0 else P * Real.log (P / Q)) ≤ _
  by_cases hP0 : P = 0
  · rw [if_pos hP0]
    have hp_zero : ∀ u ∈ s, p u = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hp).mp hP0
    have hsum0 : ∑ u ∈ s, (if p u = 0 then 0 else p u * Real.log (p u / q u)) = 0 :=
      Finset.sum_eq_zero fun u hu => by rw [if_pos (hp_zero u hu)]
    rw [hsum0]
  · rw [if_neg hP0]
    let s' : Finset U := s.filter (fun u => 0 < q u)
    have hp_out : ∀ u ∈ s, u ∉ s' → p u = 0 := fun u hu hnot => by
      have hq0 : q u = 0 := by
        have hle : q u ≤ 0 := by
          by_contra hlt
          exact hnot (Finset.mem_filter.mpr ⟨hu, not_le.mp hlt⟩)
        exact le_antisymm hle (hq u hu)
      by_contra hpne
      have hqpos := hac u hu (lt_of_le_of_ne (hp u hu) (Ne.symm hpne))
      linarith
    have hq_out : ∀ u ∈ s, u ∉ s' → q u = 0 := fun u hu hnot => by
      have hle : q u ≤ 0 := by
        by_contra hlt
        exact hnot (Finset.mem_filter.mpr ⟨hu, not_le.mp hlt⟩)
      exact le_antisymm hle (hq u hu)
    have hP_eq : ∑ u ∈ s', p u = P :=
      Finset.sum_subset (Finset.filter_subset _ s) hp_out
    have hQ_eq : ∑ u ∈ s', q u = Q :=
      Finset.sum_subset (Finset.filter_subset _ s) hq_out
    have hRHS_eq : ∑ u ∈ s', (if p u = 0 then 0 else p u * Real.log (p u / q u)) =
        ∑ u ∈ s, (if p u = 0 then 0 else p u * Real.log (p u / q u)) := by
      refine Finset.sum_subset (Finset.filter_subset _ s) fun u hu hnot => ?_
      rw [if_pos (hp_out u hu hnot)]
    rw [← hRHS_eq]
    have hw_nonneg : ∀ u ∈ s', 0 ≤ q u / Q := fun u hu =>
      div_nonneg (hq u (Finset.mem_filter.mp hu).1) (le_of_lt hQ)
    have hw_sum : ∑ u ∈ s', q u / Q = 1 := by
      rw [← Finset.sum_div, hQ_eq, div_self (ne_of_gt hQ)]
    have hz_mem : ∀ u ∈ s', p u / q u ∈ Set.Ici (0 : ℝ) := fun u hu =>
      div_nonneg (hp u (Finset.mem_filter.mp hu).1) (le_of_lt (Finset.mem_filter.mp hu).2)
    have hJensen := Real.convexOn_mul_log.map_sum_le hw_nonneg hw_sum hz_mem
    simp only [smul_eq_mul] at hJensen
    have hCenter : ∑ u ∈ s', (q u / Q) * (p u / q u) = P / Q := by
      calc
        ∑ u ∈ s', (q u / Q) * (p u / q u) = ∑ u ∈ s', p u / Q := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hqu : q u ≠ 0 := ne_of_gt (Finset.mem_filter.mp hu).2
          field_simp [hqu]
        _ = P / Q := by rw [← Finset.sum_div, hP_eq]
    have hRHS_j : ∑ u ∈ s', (q u / Q) * ((p u / q u) * Real.log (p u / q u)) =
        (∑ u ∈ s', (if p u = 0 then 0 else p u * Real.log (p u / q u))) / Q := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hqu : q u ≠ 0 := ne_of_gt (Finset.mem_filter.mp hu).2
      by_cases hp0 : p u = 0
      · simp [hp0]
      · rw [if_neg hp0]
        field_simp [hqu]
    rw [hCenter, hRHS_j] at hJensen
    have hMul := mul_le_mul_of_nonneg_right hJensen (le_of_lt hQ)
    rw [div_mul_cancel₀ _ (ne_of_gt hQ)] at hMul
    have hMul' : (P / Q * Real.log (P / Q)) * Q = P * Real.log (P / Q) := by
      rw [mul_comm (P / Q), mul_assoc, div_mul_cancel₀ _ (ne_of_gt hQ), mul_comm]
    rw [hMul'] at hMul
    exact hMul

/-- Binary Pinsker inequality `2 (a - b)² ≤ D_KL(a ‖ b)` (delegated to `ProbabilityCore.ClassicalRecovery.binary_pinsker_ineq`). -/
theorem binary_pinsker (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hac0 : 0 < a → 0 < b) (hac1 : 0 < 1 - a → 0 < 1 - b) :
    2 * (a - b) ^ 2 ≤
      (if a = 0 then 0 else a * Real.log (a / b)) +
        (if 1 - a = 0 then 0 else (1 - a) * Real.log ((1 - a) / (1 - b))) := by
  have h := ProbabilityCore.ClassicalRecovery.binary_pinsker_ineq a b ha0 ha1 hb0 hb1 hac0 hac1
  have hEq1 : (if a = 0 then (0 : ℝ) else a * Real.log (a / b)) = a * (Real.log a - Real.log b) := by
    by_cases ha : a = 0
    · simp [ha]
    · have hb : b ≠ 0 := (hac0 (lt_of_le_of_ne ha0 (Ne.symm ha))).ne'
      simp [ha, Real.log_div ha hb]
  have hEq2 : (if 1 - a = 0 then (0 : ℝ) else (1 - a) * Real.log ((1 - a) / (1 - b))) =
      (1 - a) * (Real.log (1 - a) - Real.log (1 - b)) := by
    by_cases h1a : 1 - a = 0
    · simp [h1a]
    · have h1b : 1 - b ≠ 0 := (hac1 (lt_of_le_of_ne (sub_nonneg.mpr ha1) (Ne.symm h1a))).ne'
      simp [h1a, Real.log_div h1a h1b]
  rw [hEq1, hEq2]
  exact h

/-- **Classical Pinsker's Inequality (`classical_pinsker`):**
`2 * (tvDist p q)² ≤ klDiv p q` whenever `p ≪ q` (delegated to `ProbabilityCore.ClassicalRecovery`). -/
theorem classical_pinsker {U : Type*} [Fintype U]
    (p q : ObservationalFidelity.FinDist U)
    (hac : ∀ u, 0 < p.w u → 0 < q.w u) :
    2 * (ObservationalFidelity.tvDist p q) ^ 2 ≤ klDiv p q := by
  have h := ProbabilityCore.ClassicalRecovery.classical_pinsker_divergence p q hac
  have hEq : klDiv p q = ProbabilityCore.klDiv Finset.univ p.w q.w := by
    unfold klDiv ProbabilityCore.klDiv
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hp : p.w u = 0
    · simp [hp]
    · have hq : q.w u ≠ 0 := (hac u (lt_of_le_of_ne (p.nonneg u) (Ne.symm hp))).ne'
      simp [hp, Real.log_div hp hq]
  rw [hEq]
  exact h

/-- Classical Bayesian retrodiction kernel `R_{q, K}(y, x) = q(x) K(x, y) / (K q)(y)`. -/
noncomputable def bayesKernel {X Y : Type*} [Fintype X] [Fintype Y]
    (q : ObservationalFidelity.FinDist X) (K : ObservationalFidelity.FinKernel X Y) :
    ObservationalFidelity.FinKernel Y X :=
  fun y =>
    { w x := if (ObservationalFidelity.pushKernel K q).w y = 0 then q.w x
        else q.w x * (K x).w y / (ObservationalFidelity.pushKernel K q).w y
      nonneg x := by
        split_ifs
        · exact q.nonneg x
        · exact div_nonneg (mul_nonneg (q.nonneg x) ((K x).nonneg y))
            ((ObservationalFidelity.pushKernel K q).nonneg y)
      sum_eq_one := by
        by_cases hy : (ObservationalFidelity.pushKernel K q).w y = 0
        · simp [hy, q.sum_eq_one]
        · simp only [if_neg hy, ← Finset.sum_div]
          exact div_self hy }

theorem bayesKernel_apply_pos {X Y : Type*} [Fintype X] [Fintype Y]
    (q : ObservationalFidelity.FinDist X) (K : ObservationalFidelity.FinKernel X Y)
    {y : Y} (hy : 0 < (ObservationalFidelity.pushKernel K q).w y) (x : X) :
    (bayesKernel q K y).w x = q.w x * (K x).w y / (ObservationalFidelity.pushKernel K q).w y := by
  simp [bayesKernel, ne_of_gt hy]

/-- Classical Bayesian Petz recovery pushforward `bayesRecover q K r := pushKernel (bayesKernel q K) r`. -/
noncomputable def bayesRecover {X Y : Type*} [Fintype X] [Fintype Y]
    (q : ObservationalFidelity.FinDist X) (K : ObservationalFidelity.FinKernel X Y)
    (r : ObservationalFidelity.FinDist Y) : ObservationalFidelity.FinDist X :=
  ObservationalFidelity.pushKernel (bayesKernel q K) r

/-- **Classical Bayes–Petz Recovery Bound (`classical_bayes_petz_recovery_bound`):**
`2 * tvDist(p, R_{q,K}(K p))² ≤ KL(p ‖ R_{q,K}(K p)) ≤ KL(p ‖ q) - KL(K p ‖ K q)`. -/
theorem classical_bayes_petz_recovery_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (p q : ObservationalFidelity.FinDist X) (K : ObservationalFidelity.FinKernel X Y)
    (hq : ∀ x, 0 < q.w x) (hKq : ∀ y, 0 < (ObservationalFidelity.pushKernel K q).w y) :
    2 * (ObservationalFidelity.tvDist p (bayesRecover q K (ObservationalFidelity.pushKernel K p))) ^ 2 ≤
      klDiv p (bayesRecover q K (ObservationalFidelity.pushKernel K p)) ∧
    klDiv p (bayesRecover q K (ObservationalFidelity.pushKernel K p)) ≤
      klDiv p q - klDiv (ObservationalFidelity.pushKernel K p) (ObservationalFidelity.pushKernel K q) := by
  let Kp := ObservationalFidelity.pushKernel K p
  let Kq := ObservationalFidelity.pushKernel K q
  let pRec := bayesRecover q K Kp
  have hpRec_eq : ∀ x : X, pRec.w x = q.w x * ∑ y : Y, (K x).w y * (Kp.w y / Kq.w y) := fun x => by
    simp only [pRec, bayesRecover, ObservationalFidelity.pushKernel]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [bayesKernel_apply_pos q K (hKq y) x]
    ring
  have hpRec_pos : ∀ x : X, 0 < p.w x → 0 < pRec.w x := fun x hp => by
    have hK_sum : ∑ y : Y, (K x).w y = 1 := (K x).sum_eq_one
    have hex : ∃ y₀ : Y, 0 < (K x).w y₀ := by
      by_contra hno
      push Not at hno
      have h0 : ∀ y : Y, (K x).w y = 0 := fun y => le_antisymm (hno y) ((K x).nonneg y)
      have hs : ∑ y : Y, (K x).w y = 0 := Finset.sum_eq_zero fun y _ => h0 y
      linarith
    obtain ⟨y₀, hy₀⟩ := hex
    have hKp_pos : 0 < Kp.w y₀ := by
      have hle : p.w x * (K x).w y₀ ≤ ∑ x' : X, p.w x' * (K x').w y₀ :=
        Finset.single_le_sum (fun x' _ => mul_nonneg (p.nonneg x') ((K x').nonneg y₀)) (Finset.mem_univ x)
      exact lt_of_lt_of_le (mul_pos hp hy₀) hle
    have hterm_pos : 0 < Kp.w y₀ * (bayesKernel q K y₀).w x := by
      rw [bayesKernel_apply_pos q K (hKq y₀) x]
      exact mul_pos hKp_pos (div_pos (mul_pos (hq x) hy₀) (hKq y₀))
    have hsum_ge : Kp.w y₀ * (bayesKernel q K y₀).w x ≤ pRec.w x :=
      Finset.single_le_sum (fun y _ => mul_nonneg (Kp.nonneg y) ((bayesKernel q K y).nonneg x))
        (Finset.mem_univ y₀)
    exact lt_of_lt_of_le hterm_pos hsum_ge
  have hPinsker : 2 * (ObservationalFidelity.tvDist p pRec) ^ 2 ≤ klDiv p pRec :=
    classical_pinsker p pRec hpRec_pos
  have hKL_ineq : klDiv Kp Kq ≤ klDiv p q - klDiv p pRec := by
    have hKp_expand : klDiv Kp Kq =
        ∑ x : X, p.w x * ∑ y : Y, (K x).w y * Real.log (Kp.w y / Kq.w y) := by
      unfold klDiv
      have hterm : ∀ y : Y,
          (if Kp.w y = 0 then 0 else Kp.w y * Real.log (Kp.w y / Kq.w y)) =
            (∑ x : X, p.w x * (K x).w y) * Real.log (Kp.w y / Kq.w y) := fun y => by
        split_ifs with h0
        · rw [show (∑ x : X, p.w x * (K x).w y) = Kp.w y from rfl, h0, zero_mul]
        · rfl
      simp_rw [hterm, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    have hDiff_eq : klDiv p q - klDiv p pRec =
        ∑ x : X, if p.w x = 0 then 0 else p.w x * Real.log (pRec.w x / q.w x) := by
      unfold klDiv
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hp0 : p.w x = 0
      · simp [hp0]
      · simp only [if_neg hp0]
        have hp_pos : 0 < p.w x := lt_of_le_of_ne (p.nonneg x) (Ne.symm hp0)
        have hpr_pos : 0 < pRec.w x := hpRec_pos x hp_pos
        rw [Real.log_div (ne_of_gt hp_pos) (ne_of_gt (hq x)),
          Real.log_div (ne_of_gt hp_pos) (ne_of_gt hpr_pos),
          Real.log_div (ne_of_gt hpr_pos) (ne_of_gt (hq x))]
        ring
    have hx_le : ∀ x : X,
        p.w x * ∑ y : Y, (K x).w y * Real.log (Kp.w y / Kq.w y) ≤
          if p.w x = 0 then 0 else p.w x * Real.log (pRec.w x / q.w x) := fun x => by
      by_cases hp0 : p.w x = 0
      · rw [if_pos hp0, hp0, zero_mul]
      · rw [if_neg hp0]
        have hp_pos : 0 < p.w x := lt_of_le_of_ne (p.nonneg x) (Ne.symm hp0)
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hp_pos)
        let R : ℝ := pRec.w x / q.w x
        have hR_pos : 0 < R := div_pos (hpRec_pos x hp_pos) (hq x)
        have hR_eq : ∑ y : Y, (K x).w y * (Kp.w y / Kq.w y) = R := by
          dsimp [R]
          rw [hpRec_eq x, mul_div_cancel_left₀ _ (ne_of_gt (hq x))]
        have hy_le : ∀ y : Y,
            (K x).w y * Real.log (Kp.w y / Kq.w y) - (K x).w y * Real.log R ≤
              (K x).w y * ((Kp.w y / Kq.w y) / R - 1) := fun y => by
          by_cases hk0 : (K x).w y = 0
          · simp [hk0]
          · have hk_pos : 0 < (K x).w y := lt_of_le_of_ne ((K x).nonneg y) (Ne.symm hk0)
            have hKp_y : 0 < Kp.w y := lt_of_lt_of_le (mul_pos hp_pos hk_pos)
              (Finset.single_le_sum (fun x' _ => mul_nonneg (p.nonneg x') ((K x').nonneg y)) (Finset.mem_univ x))
            have hr_pos : 0 < Kp.w y / Kq.w y := div_pos hKp_y (hKq y)
            have hlog := Real.log_le_sub_one_of_pos (div_pos hr_pos hR_pos)
            rw [Real.log_div (ne_of_gt hr_pos) (ne_of_gt hR_pos)] at hlog
            rw [← mul_sub]
            exact mul_le_mul_of_nonneg_left hlog (le_of_lt hk_pos)
        have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hy_le y
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (K x).sum_eq_one, one_mul] at hsum
        have hRHS0 : ∑ y : Y, (K x).w y * ((Kp.w y / Kq.w y) / R - 1) = 0 := by
          calc
            ∑ y : Y, (K x).w y * ((Kp.w y / Kq.w y) / R - 1)
                = (∑ y : Y, (K x).w y * (Kp.w y / Kq.w y)) / R - ∑ y : Y, (K x).w y := by
              simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, mul_div_assoc', ← Finset.sum_div]
            _ = R / R - 1 := by rw [hR_eq, (K x).sum_eq_one]
            _ = 0 := by rw [div_self (ne_of_gt hR_pos), sub_self]
        rw [hRHS0] at hsum
        linarith
    rw [hKp_expand, hDiff_eq]
    exact Finset.sum_le_sum fun x _ => hx_le x
  exact ⟨hPinsker, by linarith⟩

/-- Zero KL-drop forces exact classical Bayes-Petz reversibility (probabilistic analogue of
`Becoming.OplaxHistory.chi_bijective_iff_bc_all`). -/
theorem kl_zero_exact_reversibility {X Y : Type*} [Fintype X] [Fintype Y]
    (p q : ObservationalFidelity.FinDist X) (K : ObservationalFidelity.FinKernel X Y)
    (hq : ∀ x, 0 < q.w x) (hKq : ∀ y, 0 < (ObservationalFidelity.pushKernel K q).w y)
    (hzero : klDiv p q - klDiv (ObservationalFidelity.pushKernel K p)
      (ObservationalFidelity.pushKernel K q) = 0) :
    p = bayesRecover q K (ObservationalFidelity.pushKernel K p) := by
  obtain ⟨h1, h2⟩ := classical_bayes_petz_recovery_bound p q K hq hKq
  rw [hzero] at h2
  have htv0 : ObservationalFidelity.tvDist p (bayesRecover q K (ObservationalFidelity.pushKernel K p)) = 0 := by
    have hsq0 : (ObservationalFidelity.tvDist p (bayesRecover q K (ObservationalFidelity.pushKernel K p))) ^ 2 ≤ 0 := by
      linarith
    have hsq_eq : (ObservationalFidelity.tvDist p (bayesRecover q K (ObservationalFidelity.pushKernel K p))) ^ 2 = 0 :=
      le_antisymm hsq0 (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq_eq
  exact (FiniteProb.tvDist_eq_zero_iff _ _).mp htv0

/-- **KL-Loss Viability Risk Transfer (`kl_loss_margin_transfer`):**
Joins `classical_bayes_petz_recovery_bound` directly with `ObservationalFidelity.viability_risk_transfer_bound`:
for any `[0, 1]`-bounded macro readout `b` approximating `h` within `γ`, KL loss `ΔKL ≤ 2 δ²`
under `M` keeps the recovered risk-transfer error within `γ + η + δ`. -/
theorem kl_loss_margin_transfer {U O Y : Type*} [Fintype U] [Fintype O] [Fintype Y]
    (f : U → O) (K : ObservationalFidelity.FinKernel U U) (L : ObservationalFidelity.FinKernel O O)
    (M : ObservationalFidelity.FinKernel U Y) (q : ObservationalFidelity.FinDist U)
    (hq : ∀ u, 0 < q.w u) (hMq : ∀ y, 0 < (ObservationalFidelity.pushKernel M q).w y)
    (h : U → ℝ) (b : O → ℝ) {γ η δ : ℝ}
    (hγ : ∀ u, |h u - b (f u)| ≤ γ) (hb : ∀ o, 0 ≤ b o ∧ b o ≤ 1)
    (hδ : 0 ≤ δ) (n : ℕ) (p0 : ObservationalFidelity.FinDist U) (lam0 : ObservationalFidelity.FinDist O)
    (hKL : klDiv (ObservationalFidelity.iterKernel K n p0) q -
        klDiv (ObservationalFidelity.pushKernel M (ObservationalFidelity.iterKernel K n p0))
          (ObservationalFidelity.pushKernel M q) ≤ 2 * δ ^ 2)
    (hη : ObservationalFidelity.tvDist
        (ObservationalFidelity.pushforward f
          (bayesRecover q M (ObservationalFidelity.pushKernel M (ObservationalFidelity.iterKernel K n p0))))
        (ObservationalFidelity.iterKernel L n lam0) ≤ η) :
    |∑ u, (ObservationalFidelity.iterKernel K n p0).w u * h u -
        ∑ o, (ObservationalFidelity.iterKernel L n lam0).w o * b o| ≤ γ + η + δ := by
  let pn := ObservationalFidelity.iterKernel K n p0
  let prec := bayesRecover q M (ObservationalFidelity.pushKernel M pn)
  have hTransfer := ObservationalFidelity.viability_risk_transfer_bound f K L h b hγ hb n p0 lam0
  have hTri := ObservationalFidelity.tvDist_triangle
    (ObservationalFidelity.pushforward f pn)
    (ObservationalFidelity.pushforward f prec)
    (ObservationalFidelity.iterKernel L n lam0)
  have hPush := ObservationalFidelity.tvDist_pushforward_le f pn prec
  obtain ⟨hP1, hP2⟩ := classical_bayes_petz_recovery_bound pn q M hq hMq
  have hTV_sq : (ObservationalFidelity.tvDist pn prec) ^ 2 ≤ δ ^ 2 := by
    have h2 : 2 * (ObservationalFidelity.tvDist pn prec) ^ 2 ≤ 2 * δ ^ 2 := hP1.trans (hP2.trans hKL)
    linarith
  have hTV_le : ObservationalFidelity.tvDist pn prec ≤ δ := by
    have hnonneg := ObservationalFidelity.tvDist_nonneg pn prec
    nlinarith [sq_nonneg (ObservationalFidelity.tvDist pn prec - δ)]
  linarith [hTransfer, hTri, hPush, hTV_le, hη]

end QuantumOperatorLayer
