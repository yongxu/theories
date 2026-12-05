import OperationalSpace.Base
import OperationalSpace.Classicality
import QuantumOperatorLayer.QuantumL3
import QuantumOperatorLayer
import Mathlib.Data.Sym.Card

/-! Real simulation of finite complex experiments and local tomography of composites. -/

namespace CausalSpaceProjection

open scoped Matrix Kronecker BigOperators
open OperationalSpace OperationalSpace.Models.QuantumL3 QuantumOperatorLayer

noncomputable section

/-! ## Rotations and phase evolution -/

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

theorem complex_generator_observable_bijection {n : Type*} (M : Matrix n n ℂ) :
    Mᴴ = -M ↔ IsHermitian (Complex.I • M) := by
  unfold IsHermitian
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, neg_smul]
  constructor
  · intro h
    simp [h]
  · intro h
    have e := congrArg (Complex.I • ·) h
    simpa [smul_smul] using e

def qubitPhaseUnitary (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-Complex.I * θ), 0; 0, Complex.exp (Complex.I * θ)]

theorem qubitPhaseUnitary_isUnitary (θ : ℝ) : IsUnitary (qubitPhaseUnitary θ) := by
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


/-! ## The real operator space and simulation on a doubled space -/

/-- The transpose-fixed subspace, with its inherited real module structure. -/
def realSymSubmodule (n : Type*) : Submodule ℝ (Matrix n n ℝ) where
  carrier := {A | Aᵀ = A}
  zero_mem' := Matrix.transpose_zero
  add_mem' := fun h k => (Matrix.transpose_add _ _).trans (congrArg₂ (· + ·) h k)
  smul_mem' := fun c _ h => (Matrix.transpose_smul c _).trans (congrArg (c • ·) h)

abbrev RealSymMat (n : Type*) := ↥(realSymSubmodule n)

def RealIsPosSemidef {n : Type*} [Fintype n] (A : Matrix n n ℝ) : Prop :=
  Aᵀ = A ∧ ∀ v : n → ℝ, 0 ≤ v ⬝ᵥ (A *ᵥ v)

theorem real_gram_psd {m n : Type*} [Fintype m] [Fintype n] (L : Matrix m n ℝ) :
    RealIsPosSemidef (Lᵀ * L) := by
  refine ⟨by simp, fun v => ?_⟩
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem real_psd_smul {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : RealIsPosSemidef A)
    {c : ℝ} (hc : 0 ≤ c) : RealIsPosSemidef (c • A) := by
  refine ⟨by rw [Matrix.transpose_smul, hA.1], fun v => ?_⟩
  rw [Matrix.smul_mulVec, dotProduct_smul]
  exact mul_nonneg hc (hA.2 v)

/-- Every symmetric matrix is the difference of the Gram matrices of
`(X + 1)/2` and `(X - 1)/2`. This includes the zero-dimensional space. -/
def realQuantumBaseNormSpace (n : Type*) [Fintype n] [DecidableEq n] :
    BaseNormSpace (RealSymMat n) where
  cone A := RealIsPosSemidef A.1
  cone_zero := ⟨rfl, by intro v; change 0 ≤ v ⬝ᵥ ((0 : Matrix n n ℝ) *ᵥ v); simp⟩
  cone_add := fun {A B} hA hB => by
    refine ⟨(A + B).2, fun v => ?_⟩
    change 0 ≤ v ⬝ᵥ ((A.1 + B.1) *ᵥ v)
    rw [Matrix.add_mulVec, dotProduct_add]
    exact add_nonneg (hA.2 v) (hB.2 v)
  cone_smul hc hA := real_psd_smul hA hc
  generating X := by
    let gram := fun L : Matrix n n ℝ => (1/4 : ℝ) • (Lᵀ * L)
    have hg (L : Matrix n n ℝ) : RealIsPosSemidef (gram L) :=
      real_psd_smul (real_gram_psd L) (by norm_num)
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
  trace_nonneg := fun {X} h => by
    change 0 ≤ ∑ i, X.val i i
    refine Finset.sum_nonneg fun i _ => ?_
    simpa [Matrix.mulVec_single, dotProduct, Pi.single_apply] using h.2 (Pi.single i 1)

/-- Entrywise real block representation in real and imaginary coordinates. -/
def realifyMat {m n : Type*} (A : Matrix m n ℂ) : Matrix (m × Fin 2) (n × Fin 2) ℝ :=
  Matrix.of fun (i, a) (j, b) =>
    let z := A i j
    (!![z.re, -z.im; z.im, z.re] : Matrix (Fin 2) (Fin 2) ℝ) a b

theorem realifyMat_injective {m n : Type*} : Function.Injective (realifyMat (m := m) (n := n)) := by
  intro A B h
  apply Matrix.ext
  intro i j
  exact Complex.ext (congrFun (congrFun h (i, 0)) (j, 0))
    (congrFun (congrFun h (i, 1)) (j, 0))

theorem realifyMat_mul {l m n : Type*} [Fintype m] (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    realifyMat (A * B) = realifyMat A * realifyMat B := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases a <;> fin_cases b <;>
    simp [realifyMat, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, ← Finset.sum_neg_distrib,
      sub_eq_add_neg, add_comm]

theorem realifyMat_conjTranspose {m n : Type*} (A : Matrix m n ℂ) :
    realifyMat Aᴴ = (realifyMat A)ᵀ := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases a <;> fin_cases b <;> simp [realifyMat, Matrix.conjTranspose_apply,
    Matrix.transpose_apply]

theorem realifyMat_trace {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    (realifyMat A).trace = 2 * A.trace.re := by
  simp [Matrix.trace, realifyMat, Fintype.sum_prod_type, Fin.sum_univ_two,
    Complex.re_sum, Finset.sum_add_distrib, two_mul]

theorem realifyMat_one {n : Type*} [DecidableEq n] : realifyMat (1 : Matrix n n ℂ) = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : i = j <;> fin_cases a <;> fin_cases b <;> simp [realifyMat, Matrix.one_apply, h]

theorem realifyMat_sub {m n : Type*} (A B : Matrix m n ℂ) :
    realifyMat (A - B) = realifyMat A - realifyMat B := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases a <;> fin_cases b <;> simp [realifyMat]
  ring

theorem realifyMat_preserves_psd {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsPosSemidef A) : RealIsPosSemidef (realifyMat A) := by
  obtain ⟨L, rfl⟩ := hA.exists_gram
  rw [realifyMat_mul, realifyMat_conjTranspose]
  simpa using real_gram_psd (realifyMat L)ᵀ

def realifyState {n : Type*} [Fintype n] [DecidableEq n] (ρ : DensityState n) :
    State (realQuantumBaseNormSpace (n × Fin 2)) where
  val := ⟨(1/2 : ℝ) • realifyMat ρ.mat,
    (real_psd_smul (realifyMat_preserves_psd ρ.psd) (by norm_num : (0:ℝ) ≤ 1/2)).1⟩
  pos := real_psd_smul (realifyMat_preserves_psd ρ.psd) (by norm_num)
  unit_one := by
    change ((1/2 : ℝ) • realifyMat ρ.mat).trace = 1
    rw [Matrix.trace_smul, realifyMat_trace, ρ.trace_re]
    norm_num

abbrev realifyEffect {n : Type*} (E : Matrix n n ℂ) := realifyMat E

theorem realifyEffect_valid {n : Type*} [Fintype n] [DecidableEq n] {E : Matrix n n ℂ}
    (hE : IsPosSemidef E) (hEc : IsPosSemidef (1 - E)) :
    RealIsPosSemidef (realifyEffect E) ∧ RealIsPosSemidef (1 - realifyEffect E) := by
  exact ⟨realifyMat_preserves_psd hE, by
    simpa [realifyMat_sub, realifyMat_one] using realifyMat_preserves_psd hEc⟩

theorem realifyUnitary_orthogonal {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : IsUnitary U) :
    (realifyMat U)ᵀ * realifyMat U = 1 ∧ realifyMat U * (realifyMat U)ᵀ = 1 := by
  rw [← realifyMat_conjTranspose, ← realifyMat_mul, ← realifyMat_mul, hU.1, hU.2, realifyMat_one]
  exact ⟨rfl, rfl⟩

/-- The trace identity even holds for unrestricted evolution and readout matrices. -/
theorem single_system_real_reproduces_complex {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) (U E : Matrix n n ℂ) :
    (realifyMat E * (realifyMat U * ((1/2 : ℝ) • realifyMat ρ.mat) * (realifyMat U)ᵀ)).trace =
      (E * (U * ρ.mat * Uᴴ)).trace.re := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    ← realifyMat_conjTranspose, ← realifyMat_mul, ← realifyMat_mul, ← realifyMat_mul,
    realifyMat_trace, smul_eq_mul]
  ring



/-- With a unitary evolution and a POVM effect, the common trace is a probability. -/
theorem single_system_real_probability_bounds {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) (U E : Matrix n n ℂ) (hU : IsUnitary U)
    (hE : IsPosSemidef E) (hEc : IsPosSemidef (1 - E)) :
    (realifyEffect E * (realifyMat U * (realifyState ρ).val.val * (realifyMat U)ᵀ)).trace ∈
      Set.Icc (0 : ℝ) 1 := by
  change (realifyMat E * (realifyMat U * ((1/2 : ℝ) • realifyMat ρ.mat) *
    (realifyMat U)ᵀ)).trace ∈ _
  rw [single_system_real_reproduces_complex]
  have bounds := (effectOfMatrix E hE hEc).eval_bounds
    (densityToState ((unitaryChannel U hU).applyDensity ρ))
  change 0 ≤ (E * (unitaryChannel U hU).apply ρ.mat).trace.re ∧
    (E * (unitaryChannel U hU).apply ρ.mat).trace.re ≤ 1 at bounds
  simpa [KrausChannel.apply, unitaryChannel, Set.mem_Icc] using bounds

/-! ## Real dimensions under composition -/

def realSymDim (d : ℕ) := d * (d + 1) / 2
def complexHermDim (d : ℕ) := d * d
def quatHermDim (d : ℕ) := d * (2 * d - 1)

/-- One real coordinate per unordered pair, including equal indices. -/
def realSymCoordinates (n : Type*) : RealSymMat n ≃ₗ[ℝ] (Sym2 n → ℝ) where
  toFun A := Sym2.lift ⟨A.val, fun i j => congrFun (congrFun A.property j) i⟩
  invFun f := ⟨Matrix.of fun i j => f (Sym2.mk i j),
    Matrix.ext fun _ _ => congrArg f Sym2.eq_swap⟩
  left_inv _ := rfl
  right_inv _ := funext (Sym2.ind fun _ _ => rfl)
  map_add' _ _ := funext (Sym2.ind fun _ _ => rfl)
  map_smul' _ _ := funext (Sym2.ind fun _ _ => rfl)

theorem finrank_realSymMat (d : ℕ) : Module.finrank ℝ (RealSymMat (Fin d)) = realSymDim d := by
  rw [(realSymCoordinates (Fin d)).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Sym2.card, Fintype.card_fin, Nat.choose_two_right]
  simp [realSymDim, mul_comm]

/-- For a Hermitian matrix, the sum of the real and imaginary parts is a full
real coordinate matrix. Its symmetric and antisymmetric parts recover both components. -/
def complexHermCoordinates (n : Type*) : HermMat n ≃ₗ[ℝ] (n × n → ℝ) where
  toFun A p := (A.val p.1 p.2).re + (A.val p.1 p.2).im
  invFun f := ⟨Matrix.of fun i j =>
    (⟨(f (i,j) + f (j,i))/2, (f (i,j) - f (j,i))/2⟩ : ℂ), by
      ext i j
      apply Complex.ext <;> change _ = _ <;>
        simp <;> ring⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    have h := (herm_isHermitian A).apply_conj i j
    apply Complex.ext
    · simp [h]; ring
    · simp [h]
  right_inv f := by
    funext ⟨i,j⟩
    change (f (i,j) + f (j,i))/2 + (f (i,j) - f (j,i))/2 = f (i,j)
    ring
  map_add' A B := by
    funext ⟨i,j⟩
    change (A.val i j + B.val i j).re + (A.val i j + B.val i j).im = _
    simp [add_assoc, add_left_comm, add_comm]
  map_smul' r A := by
    funext ⟨i,j⟩
    change (r • A.val i j).re + (r • A.val i j).im = r * _
    simp [mul_add]

theorem finrank_complexHermMat (d : ℕ) :
    Module.finrank ℝ (HermMat (Fin d)) = complexHermDim d := by
  rw [(complexHermCoordinates (Fin d)).finrank_eq, Module.finrank_fintype_fun_eq_card]
  simp [complexHermDim]

theorem realSymDim_strict_excess (dA dB : ℕ) (hA : 2 ≤ dA) (hB : 2 ≤ dB) :
    realSymDim dA * realSymDim dB < realSymDim (dA * dB) := by
  have hd (k : ℕ) : realSymDim k * 2 = k * (k + 1) :=
    Nat.div_mul_cancel (Nat.two_dvd_mul_add_one _)
  suffices (realSymDim dA * 2) * (realSymDim dB * 2) < (realSymDim (dA*dB) * 2) * 2 by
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
  have h (k : ℕ) : 2 * (2 + k) - 1 = 3 + 2*k := by omega
  have hp : 2 * ((2+a)*(2+b)) - 1 = 7 + 4*a + 4*b + 2*a*b := by
    rw [show 2 * ((2+a)*(2+b)) = (7 + 4*a + 4*b + 2*a*b) + 1 by ring]
    omega
  rw [h, h, hp]
  ring_nf
  omega

theorem complex_unique_local_tomography_dim (dA dB : ℕ) (hA : 2 ≤ dA) (hB : 2 ≤ dB) :
    realSymDim dA * realSymDim dB < realSymDim (dA * dB) ∧
    complexHermDim (dA * dB) = complexHermDim dA * complexHermDim dB ∧
    quatHermDim (dA * dB) < quatHermDim dA * quatHermDim dB :=
  ⟨realSymDim_strict_excess _ _ hA hB, complexHermDim_exact_product _ _,
    quatHermDim_strict_deficit _ _ hA hB⟩



/-! ## Product tomography in complex theory -/

/-- A complex-linear probe vanishing on Hermitian inputs vanishes on every
matrix unit. Its symmetric and skew probes recover the two orientations. -/
theorem linearProbe_single_zero {n : Type*} [DecidableEq n]
    (F : Matrix n n ℂ →ₗ[ℂ] ℂ) (h : ∀ A : HermMat n, F A.val = 0) (i j : n) :
    F (Matrix.single i j 1) = 0 := by
  have hs := h (symBasis i j)
  have hk := h (skewBasis i j)
  change F (((1/2 : ℝ) : ℂ) • (elemMat i j + elemMat j i)) = 0 at hs
  change F ((((1/2 : ℝ) : ℂ) * Complex.I) • (elemMat i j - elemMat j i)) = 0 at hk
  rw [map_smul, map_add, smul_eq_mul] at hs
  rw [map_smul, map_sub, smul_eq_mul] at hk
  have a := (mul_eq_zero.mp hs).resolve_left (by norm_num)
  have b := (mul_eq_zero.mp hk).resolve_left (by norm_num [Complex.I_ne_zero])
  have he : elemMat i j = Matrix.single i j 1 := by
    ext u v
    simp [elemMat, Matrix.single, eq_comm]
  rw [← he]
  linear_combination (a + b) / 2

theorem complex_local_tomography_holds {m n : Type*}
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
    have hp := isHermitian_kronecker (herm_isHermitian A) (herm_isHermitian B)
    have hr (D : HermMat (m × n)) : star (P * D.val).trace = (P * D.val).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (herm_isHermitian D).eq,
        show Pᴴ = P from hp, Matrix.trace_mul_comm]
    change (P * (X.val - Y.val)).trace = 0
    rw [Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero]
    exact Complex.ext (h A B) ((Complex.conj_eq_iff_im.mp (hr X)).trans
      (Complex.conj_eq_iff_im.mp (hr Y)).symm)
  apply Subtype.ext
  apply Matrix.ext
  intro ⟨i,k⟩ ⟨j,l⟩
  have hleft (B : HermMat n) : F (K (Matrix.single j i 1) B.val) = 0 :=
    linearProbe_single_zero (F.comp (K.flip B.val)) (fun A => hz A B) j i
  have he := linearProbe_single_zero (F.comp (K (Matrix.single j i 1))) hleft l k
  change (((Matrix.single j i (1:ℂ) ⊗ₖ Matrix.single l k 1) * (X.val - Y.val))).trace = 0 at he
  simpa [Matrix.single_kronecker_single, Matrix.trace_single_mul, sub_eq_zero] using he



/-! ## A pair of real states invisible to all local product observables -/

def realSigmaYTensorSigmaY := realRotGen ⊗ₖ realRotGen

theorem realSigmaYTensorSigmaY_symm : realSigmaYTensorSigmaYᵀ = realSigmaYTensorSigmaY := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [realSigmaYTensorSigmaY, realRotGen]

theorem realSigmaYTensorSigmaY_sq :
    realSigmaYTensorSigmaY * realSigmaYTensorSigmaY = 1 := by
  unfold realSigmaYTensorSigmaY
  rw [← Matrix.mul_kronecker_mul, realRotGen_sq]
  convert Matrix.one_kronecker_one (α := ℝ) (m := Fin 2) (n := Fin 2) using 1
  ext ⟨i,j⟩ ⟨k,l⟩
  simp

theorem realSigmaYTensorSigmaY_trace : realSigmaYTensorSigmaY.trace = 0 := by
  rw [realSigmaYTensorSigmaY, Matrix.trace_kronecker]
  norm_num [realRotGen, Matrix.trace, Fin.sum_univ_two]

def realBlindStatePlus := (1/4 : ℝ) • (1 + realSigmaYTensorSigmaY)
def realBlindStateMinus := (1/4 : ℝ) • (1 - realSigmaYTensorSigmaY)

/-- For a symmetric involution, the positive spectral sector is a scaled Gram matrix. -/
theorem real_one_add_involution_psd {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hs : Gᵀ = G) (hg : G * G = 1) : RealIsPosSemidef (1 + G) := by
  have hid : (1/2 : ℝ) • ((1 + G)ᵀ * (1 + G)) = 1 + G := by
    simp only [Matrix.transpose_add, Matrix.transpose_one, hs, Matrix.add_mul, Matrix.mul_add,
      one_mul, mul_one, hg]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rw [← hid]
  exact real_psd_smul (real_gram_psd _) (by norm_num)

theorem realBlindStates_valid :
    (RealIsPosSemidef realBlindStatePlus ∧ realBlindStatePlus.trace = 1) ∧
    (RealIsPosSemidef realBlindStateMinus ∧ realBlindStateMinus.trace = 1) := by
  have hm := real_one_add_involution_psd (G := -realSigmaYTensorSigmaY)
    (by simp [realSigmaYTensorSigmaY_symm]) (by simp [realSigmaYTensorSigmaY_sq])
  refine ⟨⟨real_psd_smul (real_one_add_involution_psd realSigmaYTensorSigmaY_symm
    realSigmaYTensorSigmaY_sq) (by norm_num), ?_⟩, ⟨real_psd_smul
    (by simpa [sub_eq_add_neg] using hm) (by norm_num), ?_⟩⟩ <;>
    norm_num [realBlindStatePlus, realBlindStateMinus, Matrix.trace_add, Matrix.trace_sub,
      realSigmaYTensorSigmaY_trace, Matrix.trace_smul, Matrix.trace_one]

theorem realBlindStates_global_separation :
    (realSigmaYTensorSigmaY * realBlindStatePlus).trace = 1 ∧
    (realSigmaYTensorSigmaY * realBlindStateMinus).trace = -1 := by
  constructor <;> norm_num [realBlindStatePlus, realBlindStateMinus, Matrix.mul_smul,
    Matrix.mul_add, Matrix.mul_sub, realSigmaYTensorSigmaY_sq, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_one, realSigmaYTensorSigmaY_trace]

theorem realBlindStates_ne : realBlindStatePlus ≠ realBlindStateMinus := by
  intro h
  have hp := realBlindStates_global_separation.1
  rw [h, realBlindStates_global_separation.2] at hp
  norm_num at hp

theorem realBlindStates_product_blind (A B : Matrix (Fin 2) (Fin 2) ℝ)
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

theorem real_local_tomography_fails_sigmaY_witness :
    (RealIsPosSemidef realBlindStatePlus ∧ realBlindStatePlus.trace = 1) ∧
    (RealIsPosSemidef realBlindStateMinus ∧ realBlindStateMinus.trace = 1) ∧
    realBlindStatePlus ≠ realBlindStateMinus ∧
    (∀ A B : RealSymMat (Fin 2), ((A.val ⊗ₖ B.val) * realBlindStatePlus).trace =
      ((A.val ⊗ₖ B.val) * realBlindStateMinus).trace) ∧
    realSigmaYTensorSigmaYᵀ = realSigmaYTensorSigmaY ∧
    (realSigmaYTensorSigmaY * realBlindStatePlus).trace = 1 ∧
    (realSigmaYTensorSigmaY * realBlindStateMinus).trace = -1 :=
  ⟨realBlindStates_valid.1, realBlindStates_valid.2, realBlindStates_ne,
    fun A B => realBlindStates_product_blind _ _ A.property B.property,
    realSigmaYTensorSigmaY_symm, realBlindStates_global_separation⟩



/-! ## A real single-source Bell experiment -/

/-- Complexification of a real matrix in the same dimension. -/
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
  ext ⟨i,j⟩ ⟨k,l⟩
  exact Complex.ofReal_mul _ _

theorem real_psd_of_complexify {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsPosSemidef (complexifyReal A)) : RealIsPosSemidef A := by
  refine ⟨complexifyReal_injective ((complexifyReal_transpose A).trans hA.1), fun v => ?_⟩
  have h := hA.2 (fun i => (v i : ℂ))
  simpa [complexifyReal, Matrix.mulVec, dotProduct, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum] using h

def realBellPhiPlus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun i j => if i.1 = i.2 ∧ j.1 = j.2 then 1/2 else 0

def realChshA₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
def realChshA₁ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
def realChshB₀ := (1 / Real.sqrt 2) • (realChshA₀ + realChshA₁)
def realChshB₁ := (1 / Real.sqrt 2) • (realChshA₀ - realChshA₁)

theorem realBellPhiPlus_complexify : complexifyReal realBellPhiPlus = bellPhiPlus.mat := by
  ext i j
  change ((if i.1 = i.2 ∧ j.1 = j.2 then 1/2 else 0 : ℝ) : ℂ) =
    (if i.1 = i.2 ∧ j.1 = j.2 then 1/2 else 0)
  split_ifs <;> norm_num

theorem realBellPhiPlus_valid : RealIsPosSemidef realBellPhiPlus ∧ realBellPhiPlus.trace = 1 := by
  constructor
  · apply real_psd_of_complexify
    rw [realBellPhiPlus_complexify]
    exact bellPhiPlus.psd
  · rw [← complexifyReal_trace, realBellPhiPlus_complexify, bellPhiPlus.trace_re]

theorem realBellPhiPlus_pure :
    ∃ ψ : Fin 2 × Fin 2 → ℝ, ψ ⬝ᵥ ψ = 1 ∧ Matrix.vecMulVec ψ ψ = realBellPhiPlus := by
  let ψ : Fin 2 × Fin 2 → ℝ := fun p => if p.1 = p.2 then Real.sqrt (1/2) else 0
  have h (p q : Fin 2 × Fin 2) : ψ p * ψ q = realBellPhiPlus p q := by
    by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;>
      simp [ψ, hp, hq, realBellPhiPlus]
    rw [← mul_inv_rev, Real.mul_self_sqrt (by norm_num)]
  have hm : Matrix.vecMulVec ψ ψ = realBellPhiPlus := Matrix.ext h
  exact ⟨ψ, by rw [← Matrix.trace_vecMulVec, hm, realBellPhiPlus_valid.2], hm⟩

theorem realChsh_complexify :
    complexifyReal realChshA₀ = chshA₀ ∧ complexifyReal realChshA₁ = chshA₁ ∧
    complexifyReal realChshB₀ = chshB₀ ∧ complexifyReal realChshB₁ = chshB₁ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [complexifyReal, realChshA₀, realChshA₁, realChshB₀, realChshB₁,
      chshA₀, chshA₁, chshB₀, chshB₁, bellPauliX, bellPauliZ]

def RealSymmetricInvolution {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :=
  Aᵀ = A ∧ A * A = 1

theorem realChsh_involutions :
    RealSymmetricInvolution realChshA₀ ∧ RealSymmetricInvolution realChshA₁ ∧
    RealSymmetricInvolution realChshB₀ ∧ RealSymmetricInvolution realChshB₁ := by
  have liftReal {A : Matrix (Fin 2) (Fin 2) ℝ} {C : Matrix (Fin 2) (Fin 2) ℂ}
      (e : complexifyReal A = C) (h : IsHermitian C ∧ C * C = 1) :
      RealSymmetricInvolution A := by
    refine ⟨complexifyReal_injective ?_, complexifyReal_injective ?_⟩
    · rw [complexifyReal_transpose, e, h.1.eq]
    · rw [map_mul, map_one, e, h.2]
  obtain ⟨a,b,c,d⟩ := realChsh_complexify
  exact ⟨liftReal a chshA₀_involution, liftReal b chshA₁_involution,
    liftReal c chshB₀_involution, liftReal d chshB₁_involution⟩

theorem single_source_chsh_real_attains_tsirelson :
    (realBellPhiPlus * (realChshA₀ ⊗ₖ realChshB₀ + realChshA₀ ⊗ₖ realChshB₁ +
      realChshA₁ ⊗ₖ realChshB₀ - realChshA₁ ⊗ₖ realChshB₁)).trace = 2 * Real.sqrt 2 := by
  obtain ⟨a,b,c,d⟩ := realChsh_complexify
  rw [← complexifyReal_trace, map_mul, map_sub, map_add, map_add,
    realBellPhiPlus_complexify]
  simpa only [complexifyReal_kronecker, a, b, c, d, bellChshOp, chshOp] using
    (show (bellPhiPlus.mat * bellChshOp).trace.re = _ from bell_chsh_eq_two_sqrt_two.1)



/-! ## Operational effect tomography and a perfectly distinguishing real POVM -/

/-- A Gram factor and rowwise Cauchy–Schwarz bound every positive matrix by
its trace plus one times the identity, including on an empty carrier. -/
theorem isPosSemidef_le_trace_add_one_mul_one {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : IsPosSemidef P) :
    IsPosSemidef (((P.trace.re + 1 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - P) := by
  obtain ⟨L, hL⟩ := hP.exists_gram
  let R := Lᴴ
  have gram : P = Rᴴ * R := by simp only [R, Matrix.conjTranspose_conjTranspose, hL]
  have normForm (w : n → ℂ) : (star w ⬝ᵥ w).re = ∑ i, ‖w i‖ ^ 2 := by
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have tr : P.trace.re = ∑ i, ∑ j, ‖R i j‖ ^ 2 := by
    rw [gram]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    exact Finset.sum_comm
  refine ⟨(isHermitian_one.smul_real (P.trace.re + 1)).sub hP.1, fun v => ?_⟩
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
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, normForm]
  nlinarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖v j‖)]

/-- Every positive matrix is a positive scalar multiple of a bounded quantum effect. -/
theorem positive_matrix_effect_rescaling {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : IsPosSemidef P) :
    ∃ E : Matrix n n ℂ, (IsPosSemidef E ∧ IsPosSemidef (1 - E)) ∧
      P = ((P.trace.re + 1 : ℝ) : ℂ) • E := by
  let a := P.trace.re + 1
  have ha : 0 < a := by dsimp [a]; linarith [hP.trace_nonneg]
  let E := ((a⁻¹ : ℝ) : ℂ) • P
  have cancel : (a⁻¹ : ℂ) * (a : ℂ) = 1 := inv_mul_cancel₀ (by exact_mod_cast ha.ne')
  have complement : 1 - E = ((a⁻¹ : ℝ) : ℂ) • ((a : ℂ) • (1 : Matrix n n ℂ) - P) := by
    rw [smul_sub, smul_smul, Complex.ofReal_inv, cancel, one_smul]
    simp only [E, Complex.ofReal_inv]
  refine ⟨E, ⟨hP.smul_nonneg (inv_nonneg.mpr ha.le), ?_⟩, ?_⟩
  · rw [complement]
    exact (isPosSemidef_le_trace_add_one_mul_one hP).smul_nonneg (inv_nonneg.mpr ha.le)
  · dsimp only [E]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_smul]

/-- Product quantum effects already separate all Hermitian composite operators. -/
theorem complex_local_tomography_holds_effects {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (X Y : HermMat (m × n))
    (h : ∀ (E : Matrix m m ℂ) (F : Matrix n n ℂ),
      (IsPosSemidef E ∧ IsPosSemidef (1 - E)) →
      (IsPosSemidef F ∧ IsPosSemidef (1 - F)) →
      ((E ⊗ₖ F) * X.val).trace.re = ((E ⊗ₖ F) * Y.val).trace.re) :
    X = Y := by
  have pos (P : Matrix m m ℂ) (Q : Matrix n n ℂ)
      (hP : IsPosSemidef P) (hQ : IsPosSemidef Q) :
      ((P ⊗ₖ Q) * X.val).trace.re = ((P ⊗ₖ Q) * Y.val).trace.re := by
    obtain ⟨E, he, pe⟩ := positive_matrix_effect_rescaling hP
    obtain ⟨F, hf, qf⟩ := positive_matrix_effect_rescaling hQ
    calc
      _ = (P.trace.re + 1) * ((Q.trace.re + 1) * ((E ⊗ₖ F) * X.val).trace.re) := by
        conv_lhs => rw [pe, qf]
        simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.smul_mul,
          Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        ring
      _ = (P.trace.re + 1) * ((Q.trace.re + 1) * ((E ⊗ₖ F) * Y.val).trace.re) := by rw [h E F he hf]
      _ = _ := by
        conv_rhs => rw [pe, qf]
        simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.smul_mul,
          Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        ring
  apply complex_local_tomography_holds X Y
  intro A B
  obtain ⟨P, Q, hP, hQ, a⟩ := (quantumBaseNormSpace m).generating A
  obtain ⟨R, S, hR, hS, b⟩ := (quantumBaseNormSpace n).generating B
  rw [a, b]
  change (((P.val - Q.val) ⊗ₖ (R.val - S.val)) * X.val).trace.re =
    (((P.val - Q.val) ⊗ₖ (R.val - S.val)) * Y.val).trace.re
  have expand : (P.val - Q.val) ⊗ₖ (R.val - S.val) =
      (P.val ⊗ₖ R.val - P.val ⊗ₖ S.val) - (Q.val ⊗ₖ R.val - Q.val ⊗ₖ S.val) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [Matrix.kronecker_apply, Matrix.sub_apply]
    ring
  rw [expand]
  simp only [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  rw [pos P.val R.val hP hR, pos P.val S.val hP hS,
    pos Q.val R.val hQ hR, pos Q.val S.val hQ hS]

def realBlindPOVMPlus := (1 / 2 : ℝ) • (1 + realSigmaYTensorSigmaY)
def realBlindPOVMMinus := (1 / 2 : ℝ) • (1 - realSigmaYTensorSigmaY)

def realBlindStatePlusState : State (realQuantumBaseNormSpace (Fin 2 × Fin 2)) where
  val := ⟨realBlindStatePlus, realBlindStates_valid.1.1.1⟩
  pos := realBlindStates_valid.1.1
  unit_one := realBlindStates_valid.1.2

def realBlindStateMinusState : State (realQuantumBaseNormSpace (Fin 2 × Fin 2)) where
  val := ⟨realBlindStateMinus, realBlindStates_valid.2.1.1⟩
  pos := realBlindStates_valid.2.1
  unit_one := realBlindStates_valid.2.2

/-- Trace positivity of a real Gram test follows by summing the positive quadratic forms. -/
theorem real_gram_trace_nonneg {n : Type*} [Fintype n] [DecidableEq n]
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

/-- The two projectors of a symmetric involution are scaled Gram matrices. -/
theorem real_half_involution_gram {n : Type*} [Fintype n] [DecidableEq n]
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
  refine ⟨real_half_involution_gram realSigmaYTensorSigmaY_symm realSigmaYTensorSigmaY_sq, ?_⟩
  simpa only [sub_eq_add_neg, realBlindPOVMMinus] using
    real_half_involution_gram (G := -realSigmaYTensorSigmaY)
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
    exact mul_nonneg (by norm_num) (real_gram_trace_nonneg _ hX)
  · rw [realBlindPOVM_gram.2, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    exact mul_nonneg (by norm_num) (real_gram_trace_nonneg _ hX)

def realBlindEffectPlus : Effect (realQuantumBaseNormSpace (Fin 2 × Fin 2)) where
  form :=
    { toFun := fun X => (realBlindPOVMPlus * X.val).trace
      map_add' := fun X Y => by
        change (realBlindPOVMPlus * (X.val + Y.val)).trace = _
        rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun r X => by
        change (realBlindPOVMPlus * (r • X.val)).trace = _
        rw [Matrix.mul_smul, Matrix.trace_smul]
        rfl }
  nonneg_on_pos := fun hX => (realBlindPOVM_trace_nonneg hX).1
  le_unit_on_pos := fun {X} hX => by
    change (realBlindPOVMPlus * X.val).trace ≤ X.val.trace
    have total : (realBlindPOVMPlus * X.val).trace + (realBlindPOVMMinus * X.val).trace =
        X.val.trace := by
      rw [← Matrix.trace_add, ← Matrix.add_mul, realBlindPOVM_sum, one_mul]
    linarith [(realBlindPOVM_trace_nonneg hX).2]

/-- The globally readable binary POVM perfectly separates the locally blind real states. -/
theorem realBlindStates_povm_and_baseDist_one :
    (RealIsPosSemidef realBlindPOVMPlus ∧ RealIsPosSemidef realBlindPOVMMinus ∧
      realBlindPOVMPlus + realBlindPOVMMinus = 1) ∧
    (realBlindEffectPlus.eval realBlindStatePlusState = 1 ∧
      realBlindEffectPlus.eval realBlindStateMinusState = 0) ∧
    (realQuantumBaseNormSpace (Fin 2 × Fin 2)).baseDist
      realBlindStatePlusState.val realBlindStateMinusState.val = 1 := by
  have probs : realBlindEffectPlus.eval realBlindStatePlusState = 1 ∧
      realBlindEffectPlus.eval realBlindStateMinusState = 0 := by
    change (realBlindPOVMPlus * realBlindStatePlus).trace = 1 ∧
      (realBlindPOVMPlus * realBlindStateMinus).trace = 0
    simp only [realBlindPOVMPlus, Matrix.smul_mul, Matrix.add_mul, one_mul,
      Matrix.trace_smul, Matrix.trace_add, realBlindStates_valid.1.2,
      realBlindStates_valid.2.2, realBlindStates_global_separation.1,
      realBlindStates_global_separation.2, smul_eq_mul]
    norm_num
  refine ⟨⟨?_, ?_, realBlindPOVM_sum⟩, probs, le_antisymm ?_ ?_⟩
  · rw [realBlindPOVM_gram.1]
    exact real_psd_smul (real_gram_psd _) (by norm_num)
  · rw [realBlindPOVM_gram.2]
    exact real_psd_smul (real_gram_psd _) (by norm_num)
  · have upper := (realQuantumBaseNormSpace (Fin 2 × Fin 2)).baseSeminorm_le_of_split
      realBlindStatePlusState.pos realBlindStateMinusState.pos rfl
    rw [realBlindStatePlusState.unit_one, realBlindStateMinusState.unit_one] at upper
    unfold BaseNormSpace.baseDist
    linarith
  · have lower := abs_effect_diff_le_baseDist realBlindEffectPlus
      realBlindStatePlusState realBlindStateMinusState
    simpa only [probs.1, probs.2, sub_zero, abs_one] using lower

end

end CausalSpaceProjection
