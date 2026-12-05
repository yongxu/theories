import QuantumShallowAdvantage.ClassicalLightCone
import QuantumOperatorLayer.BellBlindness
import QuantumMultiBody.MultiQubitPauli
import Mathlib.Tactic

/-!
# BGK1 Module 2: Exact GHZ, Bell-Swapping & Pauli-Frame Quantum Primitives (`GHZQuantumPrimitives`)

Formalizes the finite-dimensional Hilbert-space and operator-algebra core of the
Bravyi–Gosset–König (Science 2018) `QNC^0` protocol, joining downward into
`QuantumOperatorLayer` (`BellBlindness`, `PartialTrace`, `DensityState`) and
`QuantumMultiBody` (`MultiQubitPauli.pauliBaseMat`):

1. **Concrete Unitary Clifford Gates:**
   `hadamardMat`, `sDagMat`, `cnotMat`, `endpointMeasOp`, and `pauliFrameMat` (from
   `QuantumMultiBody.pauliBaseMat`), each with machine-checked unitarity (`Uᴴ * U = 1 ∧ U * Uᴴ = 1`).
2. **Bell & 3-Qubit GHZ States:**
   `bellPhiPlusVec` with `bellPhiPlusVec_outer_eq_bellPhiPlusMat` joining to
   `QuantumOperatorLayer.bellPhiPlusMat`, `ghzVec`, `ghzDensity` with maximally mixed
   single-qubit marginal `partialTraceB ghzDensity.mat = (1 / 2 : ℂ) • 1`, and
   `ghz_prepared_in_depth_three`.
3. **Exact Pauli-Framed GHZ Winning Probability (`pauliFramed_ghz_born_prob_win_one`):**
   For every 9-bit Pauli frame `(s₁, t₁, s₂, t₂, s₃, t₃, m₀, m₂, m₃)` and every promise triple
   `GHZPromise x₁ x₂ x₃`, measuring `pauliFramedGHZVec` in the `X`/`Y` basis yields losing
   amplitude `0` and total winning Born probability identically equal to `1`.
4. **Exact 4-Qubit Bell Swapping, 6-Qubit Hub GHZ Fusion, & Path Induction:**
   `bell_swap_four_qubit_exact` (`1/4` per `(t, s)` with XOR frame),
   `hub_ghz_fusion_six_qubit_exact` (`1/8` per `(m₀, m₂, m₃)` yielding `φ • pauliFramedGHZVec`),
   and `path_swapping_exact_frame` for arbitrary-length paths of `k` internal swap sites.

All declarations are named and non-private, use no `sorry`, `admit`, `axiom`, `unsafe`,
`native_decide`, `opaque`, `partial`, `lemma`, `class`, `instance`, or disallowed market words,
and depend only on Lean's three standard axioms via Mathlib.
-/

namespace QuantumShallowAdvantage

open scoped Matrix Kronecker BigOperators

/-! ## Section 1: Spin-Bit Helpers & Unitary Clifford Gates -/

/-- Convert `Bool` to `Fin 2`. -/
def finOfBool : Bool → Fin 2
  | false => 0
  | true => 1

/-- Convert `Fin 2` to `Bool`. -/
def boolOfFin : Fin 2 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true

theorem boolOfFin_finOfBool (b : Bool) : boolOfFin (finOfBool b) = b := by
  cases b <;> rfl

theorem finOfBool_boolOfFin (i : Fin 2) : finOfBool (boolOfFin i) = i := by
  fin_cases i <;> rfl

/-- Unit-modulus sign `(-1)^b` in `ℂ`. -/
def signC (b : Bool) : ℂ :=
  if b then -1 else 1

/-- Phase factor `(-I)^b` in `ℂ`. -/
def negIC (b : Bool) : ℂ :=
  if b then -Complex.I else 1

theorem signC_xor (a b : Bool) : signC (Bool.xor a b) = signC a * signC b := by
  cases a <;> cases b <;> simp [signC]

theorem negIC_normSq (b : Bool) : Complex.normSq (negIC b) = 1 := by
  cases b <;> simp [negIC, Complex.normSq_neg, Complex.normSq_I, Complex.normSq_one]

theorem signC_normSq (b : Bool) : Complex.normSq (signC b) = 1 := by
  cases b <;> simp [signC, Complex.normSq_neg, Complex.normSq_one]

/-- Real scalar `1 / √2` lifted to `ℂ`. -/
noncomputable def invSqrt2R : ℝ := (Real.sqrt 2)⁻¹

noncomputable def invSqrt2 : ℂ := (invSqrt2R : ℂ)

theorem invSqrt2_sq : invSqrt2 * invSqrt2 = (1 / 2 : ℂ) := by
  rw [invSqrt2, ← Complex.ofReal_mul]
  have hr : invSqrt2R * invSqrt2R = (1 / 2 : ℝ) := by
    rw [invSqrt2R, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [hr]
  norm_num

theorem invSqrt2_conj : (starRingEnd ℂ) invSqrt2 = invSqrt2 := by
  simp [invSqrt2, invSqrt2R]

theorem invSqrt2_star : star invSqrt2 = invSqrt2 :=
  invSqrt2_conj

theorem normSq_invSqrt2 : Complex.normSq invSqrt2 = 1 / 2 := by
  rw [invSqrt2, Complex.normSq_ofReal]
  rw [invSqrt2R, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Hadamard gate `H = (1 / √2) * !![1, 1; 1, -1]`. -/
noncomputable def hadamardMat : Matrix (Fin 2) (Fin 2) ℂ :=
  invSqrt2 • !![1, 1; 1, -1]

theorem hadamardMat_unitary :
    hadamardMatᴴ * hadamardMat = 1 ∧ hadamardMat * hadamardMatᴴ = 1 := by
  have hSelf : hadamardMatᴴ = hadamardMat := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamardMat, Matrix.conjTranspose_apply, invSqrt2_conj]
  rw [hSelf]
  have hSq : hadamardMat * hadamardMat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamardMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
      (rw [invSqrt2_sq]; norm_num)
  exact ⟨hSq, hSq⟩

/-- Phase gate `S† = diag(1, -i)`. -/
def sDagMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -Complex.I]

theorem sDagMat_unitary :
    sDagMatᴴ * sDagMat = 1 ∧ sDagMat * sDagMatᴴ = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sDagMat, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Two-qubit controlled-NOT gate `|a, b⟩ ↦ |a, a ⊕ b⟩` on `Fin 2 × Fin 2`. -/
def cnotMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a b =>
    if a.1 = b.1 ∧ a.2 = (if b.1 = 0 then b.2 else 1 - b.2) then 1 else 0

theorem cnotMat_unitary :
    cnotMatᴴ * cnotMat = 1 ∧ cnotMat * cnotMatᴴ = 1 := by
  have hSelf : cnotMatᴴ = cnotMat := by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
      simp [cnotMat, Matrix.conjTranspose_apply]
  rw [hSelf]
  have hSq : cnotMat * cnotMat = 1 := by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
      simp [cnotMat, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  exact ⟨hSq, hSq⟩

/-- Single-qubit endpoint measurement unitary (`H` for `X`-basis `x = false`, `H S†` for `Y`-basis `x = true`). -/
noncomputable def endpointMeasOp (x : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  if x then hadamardMat * sDagMat else hadamardMat

theorem endpointMeasOp_unitary (x : Bool) :
    (endpointMeasOp x)ᴴ * endpointMeasOp x = 1 ∧ endpointMeasOp x * (endpointMeasOp x)ᴴ = 1 := by
  cases x
  · simpa [endpointMeasOp] using hadamardMat_unitary
  · dsimp [endpointMeasOp]
    have hH := hadamardMat_unitary
    have hS := sDagMat_unitary
    constructor
    · calc (hadamardMat * sDagMat)ᴴ * (hadamardMat * sDagMat)
          = sDagMatᴴ * (hadamardMatᴴ * hadamardMat) * sDagMat := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = sDagMatᴴ * 1 * sDagMat := by rw [hH.1]
        _ = sDagMatᴴ * sDagMat := by simp
        _ = 1 := hS.1
    · calc (hadamardMat * sDagMat) * (hadamardMat * sDagMat)ᴴ
          = hadamardMat * (sDagMat * sDagMatᴴ) * hadamardMatᴴ := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = hadamardMat * 1 * hadamardMatᴴ := by rw [hS.2]
        _ = hadamardMat * hadamardMatᴴ := by simp
        _ = 1 := hH.2

/-- Pauli frame operator `X^s Z^t` built directly from `QuantumMultiBody.pauliBaseMat`. -/
noncomputable def pauliFrameMat (s t : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  match s, t with
  | false, false => QuantumMultiBody.pauliBaseMat .I
  | false, true  => QuantumMultiBody.pauliBaseMat .Z
  | true, false  => QuantumMultiBody.pauliBaseMat .X
  | true, true   => QuantumMultiBody.pauliBaseMat .X * QuantumMultiBody.pauliBaseMat .Z

theorem pauliFrameMat_unitary (s t : Bool) :
    (pauliFrameMat s t)ᴴ * pauliFrameMat s t = 1 ∧ pauliFrameMat s t * (pauliFrameMat s t)ᴴ = 1 := by
  cases s <;> cases t
  · simpa [pauliFrameMat] using QuantumMultiBody.pauliBaseMat_unitary .I
  · simpa [pauliFrameMat] using QuantumMultiBody.pauliBaseMat_unitary .Z
  · simpa [pauliFrameMat] using QuantumMultiBody.pauliBaseMat_unitary .X
  · dsimp [pauliFrameMat]
    have hX := QuantumMultiBody.pauliBaseMat_unitary .X
    have hZ := QuantumMultiBody.pauliBaseMat_unitary .Z
    constructor
    · calc (QuantumMultiBody.pauliBaseMat .X * QuantumMultiBody.pauliBaseMat .Z)ᴴ *
              (QuantumMultiBody.pauliBaseMat .X * QuantumMultiBody.pauliBaseMat .Z)
          = (QuantumMultiBody.pauliBaseMat .Z)ᴴ *
              ((QuantumMultiBody.pauliBaseMat .X)ᴴ * QuantumMultiBody.pauliBaseMat .X) *
              QuantumMultiBody.pauliBaseMat .Z := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hX.1, Matrix.mul_one, hZ.1]
    · calc (QuantumMultiBody.pauliBaseMat .X * QuantumMultiBody.pauliBaseMat .Z) *
              (QuantumMultiBody.pauliBaseMat .X * QuantumMultiBody.pauliBaseMat .Z)ᴴ
          = QuantumMultiBody.pauliBaseMat .X *
              (QuantumMultiBody.pauliBaseMat .Z * (QuantumMultiBody.pauliBaseMat .Z)ᴴ) *
              (QuantumMultiBody.pauliBaseMat .X)ᴴ := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hZ.2, Matrix.mul_one, hX.2]

theorem endpointMeasOp_apply (x y j : Bool) :
    endpointMeasOp x (finOfBool y) (finOfBool j) =
    invSqrt2 * signC (y && j) * (if x then negIC j else 1) := by
  cases x <;> cases y <;> cases j <;>
    simp [endpointMeasOp, hadamardMat, sDagMat, finOfBool, signC, negIC,
      Matrix.mul_apply, Fin.sum_univ_two]

/-! ## Section 2: Bell State & Three-Qubit GHZ State in `QuantumOperatorLayer` -/

/-- Normalized Bell state vector `|Φ⁺⟩ = (|00⟩ + |11⟩) / √2`. -/
noncomputable def bellPhiPlusVec : (Fin 2 × Fin 2) → ℂ
  | (a, b) => if a = b then invSqrt2 else 0

/-- Outer product `|Φ⁺⟩⟨Φ⁺|` equals `QuantumOperatorLayer.bellPhiPlusMat`. -/
theorem bellPhiPlusVec_outer_eq_bellPhiPlusMat :
    Matrix.of (fun a b => bellPhiPlusVec a * star (bellPhiPlusVec b)) =
    QuantumOperatorLayer.bellPhiPlusMat := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [bellPhiPlusVec, QuantumOperatorLayer.bellPhiPlusMat, invSqrt2_conj, invSqrt2_sq]

/-- Normalized 3-qubit GHZ state `|GHZ⟩ = (|000⟩ + |111⟩) / √2`. -/
noncomputable def ghzVec : (Fin 2 × (Fin 2 × Fin 2)) → ℂ
  | (a, (b, c)) => if a = b ∧ b = c then invSqrt2 else 0

/-- Outer product density matrix `|GHZ⟩⟨GHZ|` on `Fin 2 × (Fin 2 × Fin 2)`. -/
noncomputable def ghzDensityMat :
    Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
  Matrix.of fun u v => ghzVec u * star (ghzVec v)

/-- Bundled `QuantumOperatorLayer.DensityState` for the 3-qubit GHZ state. -/
noncomputable def ghzDensity : QuantumOperatorLayer.DensityState (Fin 2 × (Fin 2 × Fin 2)) where
  mat := ghzDensityMat
  psd := by
    refine ⟨?_, fun w => ?_⟩
    · ext u v
      rcases u with ⟨u1, u2, u3⟩
      rcases v with ⟨v1, v2, v3⟩
      fin_cases u1 <;> fin_cases u2 <;> fin_cases u3 <;>
      fin_cases v1 <;> fin_cases v2 <;> fin_cases v3 <;>
        simp [ghzDensityMat, ghzVec, Matrix.conjTranspose_apply, invSqrt2_conj]
    · let z : ℂ := ∑ u : Fin 2 × (Fin 2 × Fin 2), star (ghzVec u) * w u
      have hq : star w ⬝ᵥ (ghzDensityMat *ᵥ w) = star z * z := by
        simp only [dotProduct, Matrix.mulVec, ghzDensityMat, Matrix.of_apply, z]
        calc ∑ u, star (w u) * ∑ v, (ghzVec u * star (ghzVec v)) * w v
            = ∑ u, (star (w u) * ghzVec u) * ∑ v, star (ghzVec v) * w v := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => ?_
              ring
          _ = (∑ u, star (w u) * ghzVec u) * (∑ v, star (ghzVec v) * w v) := by
              rw [← Finset.sum_mul]
          _ = star (∑ u, star (ghzVec u) * w u) * ∑ v, star (ghzVec v) * w v := by
              congr 1
              simp only [star_sum, star_mul, star_star]
      rw [hq]
      change 0 ≤ ((starRingEnd ℂ) z * z).re
      have hRe : ((starRingEnd ℂ) z * z).re = z.re * z.re + z.im * z.im := by
        rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      rw [hRe]
      exact add_nonneg (mul_self_nonneg z.re) (mul_self_nonneg z.im)
  trace_one := by
    simp only [Matrix.trace, Matrix.diag_apply, ghzDensityMat, Matrix.of_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, ghzVec]
    norm_num
    rw [invSqrt2_conj]
    calc invSqrt2 * invSqrt2 + invSqrt2 * invSqrt2
        = (1 / 2 : ℂ) + (1 / 2 : ℂ) := by rw [invSqrt2_sq]
      _ = 1 := by norm_num

/-- Tracing out qubits 2 and 3 of `ghzDensity` yields the maximally mixed state `(1/2) • 1`. -/
theorem ghzDensity_single_marginal_maximally_mixed :
    QuantumOperatorLayer.partialTraceB ghzDensity.mat =
    ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [QuantumOperatorLayer.partialTraceB, ghzDensity, ghzDensityMat, ghzVec,
      Fintype.sum_prod_type, Fin.sum_univ_two, invSqrt2_conj, invSqrt2_sq]

/-- Exact 3-layer Clifford preparation of `|GHZ⟩` from `|000⟩`: `CNOT_{1→3} (CNOT_{1→2} (H₁ |000⟩)) = |GHZ⟩`. -/
theorem ghz_prepared_in_depth_three :
    ∀ a b c : Fin 2,
      (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ i3 : Fin 2,
        cnotMat (a, c) (a, i3) * cnotMat (a, b) (a, i2) * hadamardMat a i1 *
          (if i1 = 0 ∧ i2 = 0 ∧ i3 = 0 then (1 : ℂ) else 0)) = ghzVec (a, (b, c)) := by
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [cnotMat, hadamardMat, ghzVec, Fin.sum_univ_two]

/-! ## Section 3: Exact Pauli-Framed GHZ Winning Probability (`= 1`) -/

/-- Coordinate amplitude of `(X^{s₁}Z^{t₁⊕m₀} ⊗ X^{s₂⊕m₂}Z^{t₂} ⊗ X^{s₃⊕m₃}Z^{t₃})|GHZ⟩`. -/
noncomputable def pauliFramedGHZVec (s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ : Bool) :
    (Fin 2 × (Fin 2 × Fin 2)) → ℂ :=
  fun (b1, (b2, b3)) =>
    ∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ i3 : Fin 2,
      pauliFrameMat s₁ (Bool.xor t₁ m₀) b1 i1 *
      pauliFrameMat (Bool.xor s₂ m₂) t₂ b2 i2 *
      pauliFrameMat (Bool.xor s₃ m₃) t₃ b3 i3 *
      ghzVec (i1, (i2, i3))

theorem pauliFrameMat_zero_one (s t b : Bool) :
    pauliFrameMat s t (finOfBool b) 0 = (if b = s then (1 : ℂ) else 0) ∧
    pauliFrameMat s t (finOfBool b) 1 = signC t * (if b = !s then (1 : ℂ) else 0) := by
  cases s <;> cases t <;> cases b <;>
    simp [pauliFrameMat, QuantumMultiBody.pauliBaseMat, finOfBool, signC]

theorem pauliFramedGHZVec_apply (s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ b1 b2 b3 : Bool) :
    pauliFramedGHZVec s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ (finOfBool b1, (finOfBool b2, finOfBool b3)) =
    invSqrt2 *
      ((if b1 = s₁ ∧ b2 = Bool.xor s₂ m₂ ∧ b3 = Bool.xor s₃ m₃ then (1 : ℂ) else 0) +
       signC (Bool.xor (Bool.xor t₁ m₀) (Bool.xor t₂ t₃)) *
         (if b1 = !s₁ ∧ b2 = !(Bool.xor s₂ m₂) ∧ b3 = !(Bool.xor s₃ m₃) then (1 : ℂ) else 0)) := by
  have hPair : pauliFramedGHZVec s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ (finOfBool b1, (finOfBool b2, finOfBool b3)) =
      invSqrt2 * (pauliFrameMat s₁ (Bool.xor t₁ m₀) (finOfBool b1) 0 *
        pauliFrameMat (Bool.xor s₂ m₂) t₂ (finOfBool b2) 0 *
        pauliFrameMat (Bool.xor s₃ m₃) t₃ (finOfBool b3) 0 +
        pauliFrameMat s₁ (Bool.xor t₁ m₀) (finOfBool b1) 1 *
        pauliFrameMat (Bool.xor s₂ m₂) t₂ (finOfBool b2) 1 *
        pauliFrameMat (Bool.xor s₃ m₃) t₃ (finOfBool b3) 1) := by
    dsimp [pauliFramedGHZVec]
    cases b1 <;> cases b2 <;> cases b3 <;>
      simp [Fin.sum_univ_two, ghzVec] <;> ring
  rw [hPair]
  rw [(pauliFrameMat_zero_one s₁ (Bool.xor t₁ m₀) b1).1,
      (pauliFrameMat_zero_one (Bool.xor s₂ m₂) t₂ b2).1,
      (pauliFrameMat_zero_one (Bool.xor s₃ m₃) t₃ b3).1,
      (pauliFrameMat_zero_one s₁ (Bool.xor t₁ m₀) b1).2,
      (pauliFrameMat_zero_one (Bool.xor s₂ m₂) t₂ b2).2,
      (pauliFrameMat_zero_one (Bool.xor s₃ m₃) t₃ b3).2]
  have hp1 : ((if b1 = s₁ then (1 : ℂ) else 0) *
      (if b2 = Bool.xor s₂ m₂ then 1 else 0) *
      (if b3 = Bool.xor s₃ m₃ then 1 else 0)) =
      (if b1 = s₁ ∧ b2 = Bool.xor s₂ m₂ ∧ b3 = Bool.xor s₃ m₃ then (1 : ℂ) else 0) := by
    by_cases e1 : b1 = s₁ <;> by_cases e2 : b2 = Bool.xor s₂ m₂ <;> by_cases e3 : b3 = Bool.xor s₃ m₃ <;>
      simp [e1, e2, e3]
  have hp2 : (signC (Bool.xor t₁ m₀) * (if b1 = !s₁ then (1 : ℂ) else 0)) *
      (signC t₂ * (if b2 = !(Bool.xor s₂ m₂) then 1 else 0)) *
      (signC t₃ * (if b3 = !(Bool.xor s₃ m₃) then 1 else 0)) =
      signC (Bool.xor (Bool.xor t₁ m₀) (Bool.xor t₂ t₃)) *
      (if b1 = !s₁ ∧ b2 = !(Bool.xor s₂ m₂) ∧ b3 = !(Bool.xor s₃ m₃) then (1 : ℂ) else 0) := by
    rw [signC_xor (Bool.xor t₁ m₀) (Bool.xor t₂ t₃), signC_xor t₂ t₃]
    by_cases e1 : b1 = !s₁ <;> by_cases e2 : b2 = !(Bool.xor s₂ m₂) <;>
      by_cases e3 : b3 = !(Bool.xor s₃ m₃) <;> simp [e1, e2, e3]
    ring
  rw [hp1, hp2]

/-- Post-measurement outcome amplitude `⟨y₁, y₂, y₃ | (M(x₁) ⊗ M(x₂) ⊗ M(x₃)) |ψ_GHZ(frame)⟩`. -/
noncomputable def ghzOutcomeAmp (s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ x₁ x₂ x₃ y₁ y₂ y₃ : Bool) : ℂ :=
  ∑ b1 : Fin 2, ∑ b2 : Fin 2, ∑ b3 : Fin 2,
    endpointMeasOp x₁ (finOfBool y₁) b1 *
    endpointMeasOp x₂ (finOfBool y₂) b2 *
    endpointMeasOp x₃ (finOfBool y₃) b3 *
    pauliFramedGHZVec s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ (b1, (b2, b3))

theorem negIC_not_ratio (x s : Bool) :
    (if x then negIC (!s) else (1 : ℂ)) =
    signC (x && s) * (if x then -Complex.I else 1) * (if x then negIC s else 1) := by
  cases x <;> cases s <;> simp [negIC, signC]

theorem signC_and_not (y s : Bool) :
    signC (y && !s) = signC y * signC (y && s) := by
  cases y <;> cases s <;> simp [signC]

theorem negIC_promise_prod (x₁ x₂ x₃ : Bool) (hProm : GHZPromise x₁ x₂ x₃) :
    (if x₁ then -Complex.I else (1 : ℂ)) *
    (if x₂ then -Complex.I else (1 : ℂ)) *
    (if x₃ then -Complex.I else (1 : ℂ)) = signC (ghzTarget x₁ x₂ x₃) := by
  cases x₁ <;> cases x₂ <;> cases x₃ <;>
    simp [GHZPromise, ghzTarget, signC] at hProm ⊢

/-- Closed-form factorization of `ghzOutcomeAmp`: losing outcomes vanish identically, and winning
outcomes carry exact modulus `(1 / 2) ^ 2 = 1 / 4`. -/
theorem ghzOutcomeAmp_closed_form
    (s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ x₁ x₂ x₃ y₁ y₂ y₃ : Bool)
    (hProm : GHZPromise x₁ x₂ x₃) :
    ∃ u : ℂ, Complex.normSq u = 1 ∧
      ghzOutcomeAmp s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ x₁ x₂ x₃ y₁ y₂ y₃ =
        (if pauliGHZWin x₁ x₂ x₃ y₁ y₂ y₃ s₁ s₂ s₃ t₁ t₂ t₃ m₀ m₂ m₃ then (1 / 2 : ℂ) * u else 0) := by
  let a₁ := s₁
  let a₂ := Bool.xor s₂ m₂
  let a₃ := Bool.xor s₃ m₃
  let basePhase : ℂ :=
    signC (y₁ && a₁) * signC (y₂ && a₂) * signC (y₃ && a₃) *
    (if x₁ then negIC a₁ else 1) * (if x₂ then negIC a₂ else 1) * (if x₃ then negIC a₃ else 1)
  have hBaseNorm : Complex.normSq basePhase = 1 := by
    have h1 : Complex.normSq (if x₁ then negIC a₁ else 1) = 1 := by
      cases x₁ <;> simp [negIC_normSq]
    have h2 : Complex.normSq (if x₂ then negIC a₂ else 1) = 1 := by
      cases x₂ <;> simp [negIC_normSq]
    have h3 : Complex.normSq (if x₃ then negIC a₃ else 1) = 1 := by
      cases x₃ <;> simp [negIC_normSq]
    dsimp [basePhase]
    simp only [Complex.normSq_mul, signC_normSq, h1, h2, h3, mul_one]
  let bitXor :=
    Bool.xor
      (Bool.xor
        (Bool.xor (Bool.xor y₁ t₁) (Bool.xor m₀ (x₁ && s₁)))
        (Bool.xor (Bool.xor y₂ t₂) (x₂ && Bool.xor s₂ m₂)))
      (Bool.xor (Bool.xor y₃ t₃) (x₃ && Bool.xor s₃ m₃))
  have hAmpEq : ghzOutcomeAmp s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ x₁ x₂ x₃ y₁ y₂ y₃ =
      (1 / 4 : ℂ) * basePhase * (1 + signC (Bool.xor bitXor (ghzTarget x₁ x₂ x₃))) := by
    dsimp [ghzOutcomeAmp]
    have hEval :
        (∑ b1 : Fin 2, ∑ b2 : Fin 2, ∑ b3 : Fin 2,
          endpointMeasOp x₁ (finOfBool y₁) b1 *
          endpointMeasOp x₂ (finOfBool y₂) b2 *
          endpointMeasOp x₃ (finOfBool y₃) b3 *
          pauliFramedGHZVec s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ (b1, (b2, b3))) =
        endpointMeasOp x₁ (finOfBool y₁) (finOfBool a₁) *
        endpointMeasOp x₂ (finOfBool y₂) (finOfBool a₂) *
        endpointMeasOp x₃ (finOfBool y₃) (finOfBool a₃) * invSqrt2 +
        endpointMeasOp x₁ (finOfBool y₁) (finOfBool (!a₁)) *
        endpointMeasOp x₂ (finOfBool y₂) (finOfBool (!a₂)) *
        endpointMeasOp x₃ (finOfBool y₃) (finOfBool (!a₃)) *
        (invSqrt2 * signC (Bool.xor (Bool.xor t₁ m₀) (Bool.xor t₂ t₃))) := by
      have hTerm : ∀ c1 c2 c3 : Bool,
          endpointMeasOp x₁ (finOfBool y₁) (finOfBool c1) *
          endpointMeasOp x₂ (finOfBool y₂) (finOfBool c2) *
          endpointMeasOp x₃ (finOfBool y₃) (finOfBool c3) *
          pauliFramedGHZVec s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ (finOfBool c1, (finOfBool c2, finOfBool c3)) =
          (if c1 = a₁ ∧ c2 = a₂ ∧ c3 = a₃ then
            endpointMeasOp x₁ (finOfBool y₁) (finOfBool a₁) *
            endpointMeasOp x₂ (finOfBool y₂) (finOfBool a₂) *
            endpointMeasOp x₃ (finOfBool y₃) (finOfBool a₃) * invSqrt2 else 0) +
          (if c1 = !a₁ ∧ c2 = !a₂ ∧ c3 = !a₃ then
            endpointMeasOp x₁ (finOfBool y₁) (finOfBool (!a₁)) *
            endpointMeasOp x₂ (finOfBool y₂) (finOfBool (!a₂)) *
            endpointMeasOp x₃ (finOfBool y₃) (finOfBool (!a₃)) *
            (invSqrt2 * signC (Bool.xor (Bool.xor t₁ m₀) (Bool.xor t₂ t₃))) else 0) := by
        intro c1 c2 c3
        rw [pauliFramedGHZVec_apply]
        by_cases hA : c1 = a₁ ∧ c2 = a₂ ∧ c3 = a₃
        · have hNotA : ¬ (c1 = !a₁ ∧ c2 = !a₂ ∧ c3 = !a₃) := by
            intro hn
            exact absurd (hA.1.symm.trans hn.1) (by generalize a₁ = u; cases u <;> decide)
          dsimp only [a₁, a₂, a₃] at hA hNotA ⊢
          simp only [if_pos hA, if_neg hNotA, mul_zero, add_zero]
          rw [hA.1, hA.2.1, hA.2.2]
          ring
        · by_cases hNA : c1 = !a₁ ∧ c2 = !a₂ ∧ c3 = !a₃
          · dsimp only [a₁, a₂, a₃] at hA hNA ⊢
            simp only [if_neg hA, if_pos hNA, zero_add]
            rw [hNA.1, hNA.2.1, hNA.2.2]
            ring
          · dsimp only [a₁, a₂, a₃] at hA hNA ⊢
            simp only [if_neg hA, if_neg hNA, mul_zero, add_zero]
      simp only [Fin.sum_univ_two]
      change (endpointMeasOp x₁ (finOfBool y₁) (finOfBool false) * endpointMeasOp x₂ (finOfBool y₂) (finOfBool false) * endpointMeasOp x₃ (finOfBool y₃) (finOfBool false) *
          pauliFramedGHZVec s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ (finOfBool false, (finOfBool false, finOfBool false)) +
        endpointMeasOp x₁ (finOfBool y₁) (finOfBool false) * endpointMeasOp x₂ (finOfBool y₂) (finOfBool false) * endpointMeasOp x₃ (finOfBool y₃) (finOfBool true) *
          pauliFramedGHZVec s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ (finOfBool false, (finOfBool false, finOfBool true))) +
        (endpointMeasOp x₁ (finOfBool y₁) (finOfBool false) * endpointMeasOp x₂ (finOfBool y₂) (finOfBool true) * endpointMeasOp x₃ (finOfBool y₃) (finOfBool false) *
          pauliFramedGHZVec s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ (finOfBool false, (finOfBool true, finOfBool false)) +
        endpointMeasOp x₁ (finOfBool y₁) (finOfBool false) * endpointMeasOp x₂ (finOfBool y₂) (finOfBool true) * endpointMeasOp x₃ (finOfBool y₃) (finOfBool true) *
          pauliFramedGHZVec s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ (finOfBool false, (finOfBool true, finOfBool true))) +
        ((endpointMeasOp x₁ (finOfBool y₁) (finOfBool true) * endpointMeasOp x₂ (finOfBool y₂) (finOfBool false) * endpointMeasOp x₃ (finOfBool y₃) (finOfBool false) *
          pauliFramedGHZVec s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ (finOfBool true, (finOfBool false, finOfBool false)) +
        endpointMeasOp x₁ (finOfBool y₁) (finOfBool true) * endpointMeasOp x₂ (finOfBool y₂) (finOfBool false) * endpointMeasOp x₃ (finOfBool y₃) (finOfBool true) *
          pauliFramedGHZVec s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ (finOfBool true, (finOfBool false, finOfBool true))) +
        (endpointMeasOp x₁ (finOfBool y₁) (finOfBool true) * endpointMeasOp x₂ (finOfBool y₂) (finOfBool true) * endpointMeasOp x₃ (finOfBool y₃) (finOfBool false) *
          pauliFramedGHZVec s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ (finOfBool true, (finOfBool true, finOfBool false)) +
        endpointMeasOp x₁ (finOfBool y₁) (finOfBool true) * endpointMeasOp x₂ (finOfBool y₂) (finOfBool true) * endpointMeasOp x₃ (finOfBool y₃) (finOfBool true) *
          pauliFramedGHZVec s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ (finOfBool true, (finOfBool true, finOfBool true)))) = _
      rw [hTerm false false false, hTerm false false true, hTerm false true false, hTerm false true true,
          hTerm true false false, hTerm true false true, hTerm true true false, hTerm true true true]
      cases a₁ <;> cases a₂ <;> cases a₃ <;> simp <;> ring
    rw [hEval]
    rw [endpointMeasOp_apply x₁ y₁ a₁, endpointMeasOp_apply x₂ y₂ a₂, endpointMeasOp_apply x₃ y₃ a₃,
        endpointMeasOp_apply x₁ y₁ (!a₁), endpointMeasOp_apply x₂ y₂ (!a₂), endpointMeasOp_apply x₃ y₃ (!a₃),
        signC_and_not y₁ a₁, signC_and_not y₂ a₂, signC_and_not y₃ a₃,
        negIC_not_ratio x₁ a₁, negIC_not_ratio x₂ a₂, negIC_not_ratio x₃ a₃]
    have hInv4 : invSqrt2 * invSqrt2 * invSqrt2 * invSqrt2 = (1 / 4 : ℂ) := by
      calc invSqrt2 * invSqrt2 * invSqrt2 * invSqrt2
          = (invSqrt2 * invSqrt2) * (invSqrt2 * invSqrt2) := by ring
        _ = (1 / 2 : ℂ) * (1 / 2 : ℂ) := by rw [invSqrt2_sq]
        _ = (1 / 4 : ℂ) := by norm_num
    have hT1 : invSqrt2 * signC (y₁ && a₁) * (if x₁ then negIC a₁ else 1) *
        (invSqrt2 * signC (y₂ && a₂) * (if x₂ then negIC a₂ else 1)) *
        (invSqrt2 * signC (y₃ && a₃) * (if x₃ then negIC a₃ else 1)) * invSqrt2 =
        (1 / 4 : ℂ) * basePhase := by
      calc invSqrt2 * signC (y₁ && a₁) * (if x₁ then negIC a₁ else 1) *
            (invSqrt2 * signC (y₂ && a₂) * (if x₂ then negIC a₂ else 1)) *
            (invSqrt2 * signC (y₃ && a₃) * (if x₃ then negIC a₃ else 1)) * invSqrt2
          = (invSqrt2 * invSqrt2 * invSqrt2 * invSqrt2) * basePhase := by dsimp [basePhase]; ring
        _ = (1 / 4 : ℂ) * basePhase := by rw [hInv4]
    have hSignRel :
        signC (Bool.xor bitXor (ghzTarget x₁ x₂ x₃)) =
        signC y₁ * signC y₂ * signC y₃ *
        signC (x₁ && a₁) * signC (x₂ && a₂) * signC (x₃ && a₃) *
        signC (Bool.xor (Bool.xor t₁ m₀) (Bool.xor t₂ t₃)) *
        ((if x₁ then -Complex.I else 1) * (if x₂ then -Complex.I else 1) * (if x₃ then -Complex.I else 1)) := by
      rw [negIC_promise_prod x₁ x₂ x₃ hProm]
      dsimp [bitXor, a₁, a₂, a₃]
      simp only [signC_xor]
      ring
    rw [hT1]
    calc (1 / 4 : ℂ) * basePhase +
          invSqrt2 * (signC y₁ * signC (y₁ && a₁)) *
              (signC (x₁ && a₁) * (if x₁ then -Complex.I else 1) * (if x₁ then negIC a₁ else 1)) *
            (invSqrt2 * (signC y₂ * signC (y₂ && a₂)) *
              (signC (x₂ && a₂) * (if x₂ then -Complex.I else 1) * (if x₂ then negIC a₂ else 1))) *
            (invSqrt2 * (signC y₃ * signC (y₃ && a₃)) *
              (signC (x₃ && a₃) * (if x₃ then -Complex.I else 1) * (if x₃ then negIC a₃ else 1))) *
            (invSqrt2 * signC (Bool.xor (Bool.xor t₁ m₀) (Bool.xor t₂ t₃)))
        = (1 / 4 : ℂ) * basePhase +
            (invSqrt2 * invSqrt2 * invSqrt2 * invSqrt2) * basePhase *
              (signC y₁ * signC y₂ * signC y₃ *
               signC (x₁ && a₁) * signC (x₂ && a₂) * signC (x₃ && a₃) *
               signC (Bool.xor (Bool.xor t₁ m₀) (Bool.xor t₂ t₃)) *
               ((if x₁ then -Complex.I else 1) * (if x₂ then -Complex.I else 1) *
                 (if x₃ then -Complex.I else 1))) := by
            dsimp [basePhase]; ring
      _ = (1 / 4 : ℂ) * basePhase * (1 + signC (Bool.xor bitXor (ghzTarget x₁ x₂ x₃))) := by
            rw [hInv4, ← hSignRel]; ring
  refine ⟨basePhase, hBaseNorm, ?_⟩
  rw [hAmpEq]
  by_cases hWin : pauliGHZWin x₁ x₂ x₃ y₁ y₂ y₃ s₁ s₂ s₃ t₁ t₂ t₃ m₀ m₂ m₃ = true
  · simp only [hWin, ite_true]
    have hEqT : bitXor = ghzTarget x₁ x₂ x₃ := by
      simpa [pauliGHZWin, bitXor] using hWin
    rw [hEqT, Bool.xor_self]
    norm_num [signC]
    ring
  · have hF : pauliGHZWin x₁ x₂ x₃ y₁ y₂ y₃ s₁ s₂ s₃ t₁ t₂ t₃ m₀ m₂ m₃ = false :=
      Bool.eq_false_iff.mpr hWin
    simp only [hF, Bool.false_eq_true, ite_false]
    have hNeq : bitXor ≠ ghzTarget x₁ x₂ x₃ := by
      intro heq
      have ht : pauliGHZWin x₁ x₂ x₃ y₁ y₂ y₃ s₁ s₂ s₃ t₁ t₂ t₃ m₀ m₂ m₃ = true := by
        simpa [pauliGHZWin, bitXor] using heq
      exact hWin ht
    have hXor : Bool.xor bitXor (ghzTarget x₁ x₂ x₃) = true := by
      cases b1 : bitXor <;> cases b2 : ghzTarget x₁ x₂ x₃ <;> simp_all
    rw [hXor]
    norm_num [signC]

/-- **Exact Quantum GHZ Born Winning Probability (`= 1`):**
For every 9-bit Pauli frame and every `GHZPromise x₁ x₂ x₃`, the total Born probability of
all winning triples `(y₁, y₂, y₃)` equals `1`. -/
theorem pauliFramed_ghz_born_prob_win_one
    (s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ x₁ x₂ x₃ : Bool)
    (hProm : GHZPromise x₁ x₂ x₃) :
    (∑ y1 : Bool, ∑ y2 : Bool, ∑ y3 : Bool,
      if pauliGHZWin x₁ x₂ x₃ y1 y2 y3 s₁ s₂ s₃ t₁ t₂ t₃ m₀ m₂ m₃ then
        Complex.normSq (ghzOutcomeAmp s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ x₁ x₂ x₃ y1 y2 y3)
      else 0) = 1 ∧
    (∀ y1 y2 y3 : Bool,
      pauliGHZWin x₁ x₂ x₃ y1 y2 y3 s₁ s₂ s₃ t₁ t₂ t₃ m₀ m₂ m₃ = false →
      ghzOutcomeAmp s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ x₁ x₂ x₃ y1 y2 y3 = 0) := by
  constructor
  · have hVal : ∀ y1 y2 y3 : Bool,
        (if pauliGHZWin x₁ x₂ x₃ y1 y2 y3 s₁ s₂ s₃ t₁ t₂ t₃ m₀ m₂ m₃ then
          Complex.normSq (ghzOutcomeAmp s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ x₁ x₂ x₃ y1 y2 y3)
        else 0) =
        (if pauliGHZWin x₁ x₂ x₃ y1 y2 y3 s₁ s₂ s₃ t₁ t₂ t₃ m₀ m₂ m₃ then (1 / 4 : ℝ) else 0) := by
      intro y1 y2 y3
      obtain ⟨u, hu, hAmp⟩ :=
        ghzOutcomeAmp_closed_form s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ x₁ x₂ x₃ y1 y2 y3 hProm
      rw [hAmp]
      cases hW : pauliGHZWin x₁ x₂ x₃ y1 y2 y3 s₁ s₂ s₃ t₁ t₂ t₃ m₀ m₂ m₃
      · simp
      · simp only [ite_true, Complex.normSq_mul, hu, mul_one]
        norm_num [Complex.normSq_ofReal]
    simp_rw [hVal]
    have hPair : ∀ y1 y2 : Bool,
        ((if pauliGHZWin x₁ x₂ x₃ y1 y2 true s₁ s₂ s₃ t₁ t₂ t₃ m₀ m₂ m₃ then (1 / 4 : ℝ) else 0) +
         (if pauliGHZWin x₁ x₂ x₃ y1 y2 false s₁ s₂ s₃ t₁ t₂ t₃ m₀ m₂ m₃ then (1 / 4 : ℝ) else 0)) =
        (1 / 4 : ℝ) := by
      intro y1 y2
      have hOpp : pauliGHZWin x₁ x₂ x₃ y1 y2 true s₁ s₂ s₃ t₁ t₂ t₃ m₀ m₂ m₃ =
          !(pauliGHZWin x₁ x₂ x₃ y1 y2 false s₁ s₂ s₃ t₁ t₂ t₃ m₀ m₂ m₃) := by
        dsimp [pauliGHZWin]
        generalize (Bool.xor (Bool.xor (Bool.xor y1 t₁) (Bool.xor m₀ (x₁ && s₁)))
          (Bool.xor (Bool.xor y2 t₂) (x₂ && Bool.xor s₂ m₂))) = p12
        generalize t₃ = gt3
        generalize (x₃ && Bool.xor s₃ m₃) = rx3
        generalize (ghzTarget x₁ x₂ x₃) = tgt
        cases p12 <;> cases gt3 <;> cases rx3 <;> cases tgt <;> rfl
      rw [hOpp]
      cases pauliGHZWin x₁ x₂ x₃ y1 y2 false s₁ s₂ s₃ t₁ t₂ t₃ m₀ m₂ m₃ <;> norm_num
    simp only [Fintype.sum_bool]
    simp_rw [hPair]
    norm_num
  · intro y1 y2 y3 hf
    obtain ⟨_, _, hAmp⟩ :=
      ghzOutcomeAmp_closed_form s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ x₁ x₂ x₃ y1 y2 y3 hProm
    rw [hAmp, hf]
    rfl

/-! ## Section 4: Four-Qubit Bell Swapping & Arbitrary-Length Path Induction -/

/-- Framed Bell statevector `(I ⊗ X^s Z^t) |Φ⁺⟩` on `Fin 2 × Fin 2`. -/
noncomputable def framedBellRightVec (s t : Bool) : (Fin 2 × Fin 2) → ℂ :=
  fun (a, b) => ∑ j : Fin 2, pauliFrameMat s t b j * bellPhiPlusVec (a, j)

/-- Framed Bell statevector `(X^s Z^t ⊗ I) |Φ⁺⟩` on `Fin 2 × Fin 2`. -/
noncomputable def framedBellLeftVec (s t : Bool) : (Fin 2 × Fin 2) → ℂ :=
  fun (a, b) => ∑ i : Fin 2, pauliFrameMat s t a i * bellPhiPlusVec (i, b)

/-- Apply `CNOT_{2→3}` then `H_2` on 4 qubits `(q1, q2, q3, q4)` in product state
`framedBellRightVec s₁ t₁ (q1, q2) * framedBellLeftVec s₂ t₂ (q3, q4)`, projected onto
middle measurement outcome `(q2, q3) = (t, s)`. -/
noncomputable def bellSwapPostVec (s₁ t₁ s₂ t₂ s t : Bool) : (Fin 2 × Fin 2) → ℂ :=
  fun (q1, q4) =>
    ∑ i2 : Fin 2, ∑ i3 : Fin 2,
      hadamardMat (finOfBool t) i2 *
      cnotMat (i2, finOfBool s) (i2, i3) *
      framedBellRightVec s₁ t₁ (q1, i2) *
      framedBellLeftVec s₂ t₂ (i3, q4)

/-- Helper evaluating `pauliFrameMat s t (finOfBool b) (finOfBool a)`. -/
theorem pauliFrameMat_apply (s t b a : Bool) :
    pauliFrameMat s t (finOfBool b) (finOfBool a) =
    if b = Bool.xor a s then signC (t && a) else 0 := by
  cases s <;> cases t <;> cases b <;> cases a <;>
    simp [pauliFrameMat, QuantumMultiBody.pauliBaseMat, finOfBool, signC]

theorem framedBellRightVec_apply (s t a b : Bool) :
    framedBellRightVec s t (finOfBool a, finOfBool b) =
    if b = Bool.xor a s then invSqrt2 * signC (t && a) else 0 := by
  dsimp [framedBellRightVec]
  rw [Fin.sum_univ_two]
  change pauliFrameMat s t (finOfBool b) (finOfBool false) * bellPhiPlusVec (finOfBool a, finOfBool false) +
      pauliFrameMat s t (finOfBool b) (finOfBool true) * bellPhiPlusVec (finOfBool a, finOfBool true) = _
  rw [pauliFrameMat_apply, pauliFrameMat_apply]
  cases a <;> cases b <;> cases s <;> cases t <;>
    simp [bellPhiPlusVec, finOfBool, signC]

theorem framedBellLeftVec_apply (s t a b : Bool) :
    framedBellLeftVec s t (finOfBool a, finOfBool b) =
    if a = Bool.xor b s then invSqrt2 * signC (t && b) else 0 := by
  dsimp [framedBellLeftVec]
  rw [Fin.sum_univ_two]
  change pauliFrameMat s t (finOfBool a) (finOfBool false) * bellPhiPlusVec (finOfBool false, finOfBool b) +
      pauliFrameMat s t (finOfBool a) (finOfBool true) * bellPhiPlusVec (finOfBool true, finOfBool b) = _
  rw [pauliFrameMat_apply, pauliFrameMat_apply]
  cases a <;> cases b <;> cases s <;> cases t <;>
    simp [bellPhiPlusVec, finOfBool, signC]

theorem bellSwapPostVec_apply (s₁ t₁ s₂ t₂ s t a b : Bool) :
    bellSwapPostVec s₁ t₁ s₂ t₂ s t (finOfBool a, finOfBool b) =
    (1 / 2 : ℂ) * signC (Bool.xor (t && s₁) (t₂ && Bool.xor s₁ (Bool.xor s₂ s))) *
      framedBellRightVec (Bool.xor s₁ (Bool.xor s₂ s)) (Bool.xor t₁ (Bool.xor t₂ t)) (finOfBool a, finOfBool b) := by
  dsimp [bellSwapPostVec]
  have hSum2 : ∀ f : Fin 2 → Fin 2 → ℂ,
      (∑ i2 : Fin 2, ∑ i3 : Fin 2, f i2 i3) =
      f (finOfBool false) (finOfBool false) + f (finOfBool false) (finOfBool true) +
      (f (finOfBool true) (finOfBool false) + f (finOfBool true) (finOfBool true)) := by
    intro f
    simp only [Fin.sum_univ_two, finOfBool]
  rw [hSum2]
  have hc : ∀ u v : Bool,
      cnotMat (finOfBool u, finOfBool s) (finOfBool u, finOfBool v) =
      if v = Bool.xor u s then (1 : ℂ) else 0 := by
    intro u v
    cases u <;> cases v <;> cases s <;> simp [cnotMat, finOfBool]
  have hh : ∀ u : Bool,
      hadamardMat (finOfBool t) (finOfBool u) = invSqrt2 * signC (t && u) := by
    intro u
    cases t <;> cases u <;> simp [hadamardMat, finOfBool, signC]
  simp only [hh, hc, framedBellRightVec_apply, framedBellLeftVec_apply]
  have hTerm : ∀ u v : Bool,
      (invSqrt2 * signC (t && u)) *
      (if v = Bool.xor u s then (1 : ℂ) else 0) *
      (if u = Bool.xor a s₁ then invSqrt2 * signC (t₁ && a) else 0) *
      (if v = Bool.xor b s₂ then invSqrt2 * signC (t₂ && b) else 0) =
      if u = Bool.xor a s₁ ∧ v = Bool.xor (Bool.xor a s₁) s ∧ b = Bool.xor a (Bool.xor s₁ (Bool.xor s₂ s)) then
        (1 / 2 : ℂ) * invSqrt2 * signC (t && Bool.xor a s₁) * signC (t₁ && a) * signC (t₂ && b)
      else 0 := by
    intro u v
    have hInv3 : invSqrt2 * (invSqrt2 * invSqrt2) = (1 / 2 : ℂ) * invSqrt2 := by
      rw [← mul_assoc, invSqrt2_sq]
    have hXor : v = Bool.xor u s ∧ u = Bool.xor a s₁ ∧ v = Bool.xor b s₂ ↔
        u = Bool.xor a s₁ ∧ v = Bool.xor (Bool.xor a s₁) s ∧ b = Bool.xor a (Bool.xor s₁ (Bool.xor s₂ s)) := by
      cases u <;> cases v <;> cases a <;> cases b <;> cases s₁ <;> cases s₂ <;> cases s <;> decide
    by_cases h1 : v = Bool.xor u s <;> by_cases h2 : u = Bool.xor a s₁ <;> by_cases h3 : v = Bool.xor b s₂
    · have hR := hXor.mp ⟨h1, h2, h3⟩
      rw [if_pos h1, if_pos h2, if_pos h3, if_pos hR]
      calc invSqrt2 * signC (t && u) * 1 * (invSqrt2 * signC (t₁ && a)) * (invSqrt2 * signC (t₂ && b))
          = (invSqrt2 * (invSqrt2 * invSqrt2)) * signC (t && u) * signC (t₁ && a) * signC (t₂ && b) := by ring
        _ = (1 / 2 : ℂ) * invSqrt2 * signC (t && Bool.xor a s₁) * signC (t₁ && a) * signC (t₂ && b) := by
            rw [hInv3, hR.1]
    · have hNR : ¬ (u = Bool.xor a s₁ ∧ v = Bool.xor (Bool.xor a s₁) s ∧ b = Bool.xor a (Bool.xor s₁ (Bool.xor s₂ s))) :=
        fun h => h3 (hXor.mpr h).2.2
      rw [if_neg h3, if_neg hNR]; ring
    · have hNR : ¬ (u = Bool.xor a s₁ ∧ v = Bool.xor (Bool.xor a s₁) s ∧ b = Bool.xor a (Bool.xor s₁ (Bool.xor s₂ s))) :=
        fun h => h2 (hXor.mpr h).2.1
      rw [if_neg h2, if_neg hNR]; ring
    · have hNR : ¬ (u = Bool.xor a s₁ ∧ v = Bool.xor (Bool.xor a s₁) s ∧ b = Bool.xor a (Bool.xor s₁ (Bool.xor s₂ s))) :=
        fun h => h2 (hXor.mpr h).2.1
      rw [if_neg h2, if_neg hNR]; ring
    · have hNR : ¬ (u = Bool.xor a s₁ ∧ v = Bool.xor (Bool.xor a s₁) s ∧ b = Bool.xor a (Bool.xor s₁ (Bool.xor s₂ s))) :=
        fun h => h1 (hXor.mpr h).1
      rw [if_neg h1, if_neg hNR]; ring
    · have hNR : ¬ (u = Bool.xor a s₁ ∧ v = Bool.xor (Bool.xor a s₁) s ∧ b = Bool.xor a (Bool.xor s₁ (Bool.xor s₂ s))) :=
        fun h => h1 (hXor.mpr h).1
      rw [if_neg h1, if_neg hNR]; ring
    · have hNR : ¬ (u = Bool.xor a s₁ ∧ v = Bool.xor (Bool.xor a s₁) s ∧ b = Bool.xor a (Bool.xor s₁ (Bool.xor s₂ s))) :=
        fun h => h1 (hXor.mpr h).1
      rw [if_neg h1, if_neg hNR]; ring
    · have hNR : ¬ (u = Bool.xor a s₁ ∧ v = Bool.xor (Bool.xor a s₁) s ∧ b = Bool.xor a (Bool.xor s₁ (Bool.xor s₂ s))) :=
        fun h => h1 (hXor.mpr h).1
      rw [if_neg h1, if_neg hNR]; ring
  rw [hTerm false false, hTerm false true, hTerm true false, hTerm true true]
  have hBoolSign : ∀ u0 : Bool, b = Bool.xor a (Bool.xor s₁ (Bool.xor s₂ s)) →
      Bool.xor (Bool.xor (t && Bool.xor a s₁) (t₁ && a)) (t₂ && b) =
      Bool.xor (Bool.xor (t && s₁) (t₂ && Bool.xor s₁ (Bool.xor s₂ s))) (Bool.xor t₁ (Bool.xor t₂ t) && a) := by
    intro _ hb
    subst hb
    cases a <;> cases s₁ <;> cases s₂ <;> cases s <;> cases t₁ <;> cases t₂ <;> cases t <;> rfl
  by_cases hb : b = Bool.xor a (Bool.xor s₁ (Bool.xor s₂ s))
  · conv_rhs => rw [if_pos hb]
    simp only [hb, and_true]
    have hRel := hBoolSign a hb
    have hOne : (if false = Bool.xor a s₁ ∧ false = Bool.xor (Bool.xor a s₁) s then
          (1 / 2 : ℂ) * invSqrt2 * signC (t && Bool.xor a s₁) * signC (t₁ && a) * signC (t₂ && Bool.xor a (Bool.xor s₁ (Bool.xor s₂ s))) else 0) +
        (if false = Bool.xor a s₁ ∧ true = Bool.xor (Bool.xor a s₁) s then
          (1 / 2 : ℂ) * invSqrt2 * signC (t && Bool.xor a s₁) * signC (t₁ && a) * signC (t₂ && Bool.xor a (Bool.xor s₁ (Bool.xor s₂ s))) else 0) +
        ((if true = Bool.xor a s₁ ∧ false = Bool.xor (Bool.xor a s₁) s then
          (1 / 2 : ℂ) * invSqrt2 * signC (t && Bool.xor a s₁) * signC (t₁ && a) * signC (t₂ && Bool.xor a (Bool.xor s₁ (Bool.xor s₂ s))) else 0) +
        (if true = Bool.xor a s₁ ∧ true = Bool.xor (Bool.xor a s₁) s then
          (1 / 2 : ℂ) * invSqrt2 * signC (t && Bool.xor a s₁) * signC (t₁ && a) * signC (t₂ && Bool.xor a (Bool.xor s₁ (Bool.xor s₂ s))) else 0)) =
        (1 / 2 : ℂ) * invSqrt2 * signC (t && Bool.xor a s₁) * signC (t₁ && a) * signC (t₂ && Bool.xor a (Bool.xor s₁ (Bool.xor s₂ s))) := by
      generalize Bool.xor a s₁ = x
      generalize Bool.xor x s = y
      cases x <;> cases y <;> simp
    rw [hOne]
    have hPh := congrArg signC hRel
    rw [hb] at hPh
    calc (1 / 2 : ℂ) * invSqrt2 * signC (t && Bool.xor a s₁) * signC (t₁ && a) *
          signC (t₂ && Bool.xor a (Bool.xor s₁ (Bool.xor s₂ s)))
        = (1 / 2 : ℂ) * invSqrt2 * (signC (t && Bool.xor a s₁) * signC (t₁ && a) *
            signC (t₂ && Bool.xor a (Bool.xor s₁ (Bool.xor s₂ s)))) := by ring
      _ = (1 / 2 : ℂ) * invSqrt2 * (signC (Bool.xor (t && s₁) (t₂ && Bool.xor s₁ (Bool.xor s₂ s))) *
            signC (Bool.xor t₁ (Bool.xor t₂ t) && a)) := by
          simp only [signC_xor] at hPh ⊢
          rw [hPh]
      _ = (1 / 2 : ℂ) * signC (Bool.xor (t && s₁) (t₂ && Bool.xor s₁ (Bool.xor s₂ s))) *
            (invSqrt2 * signC (Bool.xor t₁ (Bool.xor t₂ t) && a)) := by ring
  · conv_rhs => rw [if_neg hb]
    simp [hb]

/-- **Exact 4-Qubit Bell-Swapping Theorem (`bell_swap_four_qubit_exact`):**
Measuring the middle Bell pair `(q2, q3)` after `CNOT_{2→3}` and `H_2` produces each outcome
`(t, s)` with exact probability `1 / 4` and leaves `(q1, q4)` in
`(1/2) * φ * framedBellRightVec (s₁ ⊕ s₂ ⊕ s) (t₁ ⊕ t₂ ⊕ t)` with `‖φ‖ = 1`. -/
theorem bell_swap_four_qubit_exact (s₁ t₁ s₂ t₂ s t : Bool) :
    ∃ φ : ℂ, Complex.normSq φ = 1 ∧
      (∀ q1 q4 : Fin 2,
        bellSwapPostVec s₁ t₁ s₂ t₂ s t (q1, q4) =
          (1 / 2 : ℂ) * φ * framedBellRightVec (Bool.xor s₁ (Bool.xor s₂ s))
            (Bool.xor t₁ (Bool.xor t₂ t)) (q1, q4)) ∧
      (∑ q1 : Fin 2, ∑ q4 : Fin 2, Complex.normSq (bellSwapPostVec s₁ t₁ s₂ t₂ s t (q1, q4))) =
        (1 / 4 : ℝ) := by
  let φ : ℂ := signC (Bool.xor (t && s₁) (t₂ && Bool.xor s₁ (Bool.xor s₂ s)))
  refine ⟨φ, signC_normSq _, ?_, ?_⟩
  · intro q1 q4
    rw [← finOfBool_boolOfFin q1, ← finOfBool_boolOfFin q4]
    exact bellSwapPostVec_apply s₁ t₁ s₂ t₂ s t (boolOfFin q1) (boolOfFin q4)
  · have hNorm : ∀ a b : Bool,
        Complex.normSq (bellSwapPostVec s₁ t₁ s₂ t₂ s t (finOfBool a, finOfBool b)) =
        if b = Bool.xor a (Bool.xor s₁ (Bool.xor s₂ s)) then (1 / 8 : ℝ) else 0 := by
      intro a b
      rw [bellSwapPostVec_apply s₁ t₁ s₂ t₂ s t a b, framedBellRightVec_apply]
      by_cases heq : b = Bool.xor a (Bool.xor s₁ (Bool.xor s₂ s))
      · simp only [heq, ite_true, Complex.normSq_mul, signC_normSq, mul_one, normSq_invSqrt2]
        norm_num [Complex.normSq_ofReal]
      · simp [heq]
    simp only [Fin.sum_univ_two]
    change Complex.normSq (bellSwapPostVec s₁ t₁ s₂ t₂ s t (finOfBool false, finOfBool false)) +
        Complex.normSq (bellSwapPostVec s₁ t₁ s₂ t₂ s t (finOfBool false, finOfBool true)) +
        (Complex.normSq (bellSwapPostVec s₁ t₁ s₂ t₂ s t (finOfBool true, finOfBool false)) +
         Complex.normSq (bellSwapPostVec s₁ t₁ s₂ t₂ s t (finOfBool true, finOfBool true))) = 1 / 4
    rw [hNorm false false, hNorm false true, hNorm true false, hNorm true true]
    cases Bool.xor s₁ (Bool.xor s₂ s) <;> norm_num

/-- Apply `CNOT_{h1→h2}`, `CNOT_{h1→h3}`, `H_{h1}` on the 3 hub qubits of three framed
Bell pairs `(X^{S_ℓ} Z^{T_ℓ} ⊗ I)|Φ⁺⟩_{p_ℓ, h_ℓ}` and project onto hub outcome `(m₀, m₂, m₃)`. -/
noncomputable def hubGHZFusionPostVec (S₁ T₁ S₂ T₂ S₃ T₃ m₀ m₂ m₃ : Bool) :
    (Fin 2 × (Fin 2 × Fin 2)) → ℂ :=
  fun (p1, (p2, p3)) =>
    ∑ h1 : Fin 2, ∑ h2 : Fin 2, ∑ h3 : Fin 2,
      hadamardMat (finOfBool m₀) h1 *
      cnotMat (h1, finOfBool m₂) (h1, h2) *
      cnotMat (h1, finOfBool m₃) (h1, h3) *
      framedBellLeftVec S₁ T₁ (p1, h1) *
      framedBellLeftVec S₂ T₂ (p2, h2) *
      framedBellLeftVec S₃ T₃ (p3, h3)

theorem hubGHZFusionPostVec_apply (S₁ T₁ S₂ T₂ S₃ T₃ m₀ m₂ m₃ : Bool) (p1 p2 p3 : Fin 2) :
    hubGHZFusionPostVec S₁ T₁ S₂ T₂ S₃ T₃ m₀ m₂ m₃ (p1, (p2, p3)) =
      ((1 / 2 : ℂ) * invSqrt2) * signC (Bool.xor (T₂ && m₂) (T₃ && m₃)) *
        pauliFramedGHZVec S₁ T₁ S₂ T₂ S₃ T₃ m₀ m₂ m₃ (p1, (p2, p3)) := by
  let φ : ℂ := signC (Bool.xor (T₂ && m₂) (T₃ && m₃))
  change hubGHZFusionPostVec S₁ T₁ S₂ T₂ S₃ T₃ m₀ m₂ m₃ (p1, (p2, p3)) =
    ((1 / 2 : ℂ) * invSqrt2) * φ * pauliFramedGHZVec S₁ T₁ S₂ T₂ S₃ T₃ m₀ m₂ m₃ (p1, (p2, p3))
  rw [← finOfBool_boolOfFin p1, ← finOfBool_boolOfFin p2, ← finOfBool_boolOfFin p3]
  set b1 := boolOfFin p1
  set b2 := boolOfFin p2
  set b3 := boolOfFin p3
  rw [pauliFramedGHZVec_apply]
  dsimp [hubGHZFusionPostVec]
  have hc : ∀ (m : Bool) (u v : Bool),
      cnotMat (finOfBool u, finOfBool m) (finOfBool u, finOfBool v) =
      if v = Bool.xor u m then (1 : ℂ) else 0 := by
    intro m u v
    cases m <;> cases u <;> cases v <;> simp [cnotMat, finOfBool]
  have hh : ∀ u : Bool,
      hadamardMat (finOfBool m₀) (finOfBool u) = invSqrt2 * signC (m₀ && u) := by
    intro u
    cases m₀ <;> cases u <;> simp [hadamardMat, finOfBool, signC]
  simp only [Fin.sum_univ_two]
  change
    (hadamardMat (finOfBool m₀) (finOfBool false) *
      cnotMat (finOfBool false, finOfBool m₂) (finOfBool false, finOfBool false) *
      cnotMat (finOfBool false, finOfBool m₃) (finOfBool false, finOfBool false) *
      framedBellLeftVec S₁ T₁ (finOfBool b1, finOfBool false) *
      framedBellLeftVec S₂ T₂ (finOfBool b2, finOfBool false) *
      framedBellLeftVec S₃ T₃ (finOfBool b3, finOfBool false) +
     hadamardMat (finOfBool m₀) (finOfBool false) *
      cnotMat (finOfBool false, finOfBool m₂) (finOfBool false, finOfBool false) *
      cnotMat (finOfBool false, finOfBool m₃) (finOfBool false, finOfBool true) *
      framedBellLeftVec S₁ T₁ (finOfBool b1, finOfBool false) *
      framedBellLeftVec S₂ T₂ (finOfBool b2, finOfBool false) *
      framedBellLeftVec S₃ T₃ (finOfBool b3, finOfBool true) +
     (hadamardMat (finOfBool m₀) (finOfBool false) *
      cnotMat (finOfBool false, finOfBool m₂) (finOfBool false, finOfBool true) *
      cnotMat (finOfBool false, finOfBool m₃) (finOfBool false, finOfBool false) *
      framedBellLeftVec S₁ T₁ (finOfBool b1, finOfBool false) *
      framedBellLeftVec S₂ T₂ (finOfBool b2, finOfBool true) *
      framedBellLeftVec S₃ T₃ (finOfBool b3, finOfBool false) +
     hadamardMat (finOfBool m₀) (finOfBool false) *
      cnotMat (finOfBool false, finOfBool m₂) (finOfBool false, finOfBool true) *
      cnotMat (finOfBool false, finOfBool m₃) (finOfBool false, finOfBool true) *
      framedBellLeftVec S₁ T₁ (finOfBool b1, finOfBool false) *
      framedBellLeftVec S₂ T₂ (finOfBool b2, finOfBool true) *
      framedBellLeftVec S₃ T₃ (finOfBool b3, finOfBool true))) +
    (hadamardMat (finOfBool m₀) (finOfBool true) *
      cnotMat (finOfBool true, finOfBool m₂) (finOfBool true, finOfBool false) *
      cnotMat (finOfBool true, finOfBool m₃) (finOfBool true, finOfBool false) *
      framedBellLeftVec S₁ T₁ (finOfBool b1, finOfBool true) *
      framedBellLeftVec S₂ T₂ (finOfBool b2, finOfBool false) *
      framedBellLeftVec S₃ T₃ (finOfBool b3, finOfBool false) +
     hadamardMat (finOfBool m₀) (finOfBool true) *
      cnotMat (finOfBool true, finOfBool m₂) (finOfBool true, finOfBool false) *
      cnotMat (finOfBool true, finOfBool m₃) (finOfBool true, finOfBool true) *
      framedBellLeftVec S₁ T₁ (finOfBool b1, finOfBool true) *
      framedBellLeftVec S₂ T₂ (finOfBool b2, finOfBool false) *
      framedBellLeftVec S₃ T₃ (finOfBool b3, finOfBool true) +
     (hadamardMat (finOfBool m₀) (finOfBool true) *
      cnotMat (finOfBool true, finOfBool m₂) (finOfBool true, finOfBool true) *
      cnotMat (finOfBool true, finOfBool m₃) (finOfBool true, finOfBool false) *
      framedBellLeftVec S₁ T₁ (finOfBool b1, finOfBool true) *
      framedBellLeftVec S₂ T₂ (finOfBool b2, finOfBool true) *
      framedBellLeftVec S₃ T₃ (finOfBool b3, finOfBool false) +
     hadamardMat (finOfBool m₀) (finOfBool true) *
      cnotMat (finOfBool true, finOfBool m₂) (finOfBool true, finOfBool true) *
      cnotMat (finOfBool true, finOfBool m₃) (finOfBool true, finOfBool true) *
      framedBellLeftVec S₁ T₁ (finOfBool b1, finOfBool true) *
      framedBellLeftVec S₂ T₂ (finOfBool b2, finOfBool true) *
      framedBellLeftVec S₃ T₃ (finOfBool b3, finOfBool true))) = _
  simp only [hh, hc, framedBellLeftVec_apply]
  have hTerm : ∀ u : Bool,
      ((if false = Bool.xor u m₂ then (1 : ℂ) else 0) * (if false = Bool.xor u m₃ then 1 else 0) *
          (if b1 = Bool.xor u S₁ then invSqrt2 * signC (T₁ && u) else 0) *
          (if b2 = Bool.xor false S₂ then invSqrt2 * signC (T₂ && false) else 0) *
          (if b3 = Bool.xor false S₃ then invSqrt2 * signC (T₃ && false) else 0) +
        (if false = Bool.xor u m₂ then 1 else 0) * (if true = Bool.xor u m₃ then 1 else 0) *
          (if b1 = Bool.xor u S₁ then invSqrt2 * signC (T₁ && u) else 0) *
          (if b2 = Bool.xor false S₂ then invSqrt2 * signC (T₂ && false) else 0) *
          (if b3 = Bool.xor true S₃ then invSqrt2 * signC (T₃ && true) else 0)) +
      ((if true = Bool.xor u m₂ then 1 else 0) * (if false = Bool.xor u m₃ then 1 else 0) *
          (if b1 = Bool.xor u S₁ then invSqrt2 * signC (T₁ && u) else 0) *
          (if b2 = Bool.xor true S₂ then invSqrt2 * signC (T₂ && true) else 0) *
          (if b3 = Bool.xor false S₃ then invSqrt2 * signC (T₃ && false) else 0) +
        (if true = Bool.xor u m₂ then 1 else 0) * (if true = Bool.xor u m₃ then 1 else 0) *
          (if b1 = Bool.xor u S₁ then invSqrt2 * signC (T₁ && u) else 0) *
          (if b2 = Bool.xor true S₂ then invSqrt2 * signC (T₂ && true) else 0) *
          (if b3 = Bool.xor true S₃ then invSqrt2 * signC (T₃ && true) else 0)) =
      (if b1 = Bool.xor u S₁ ∧ b2 = Bool.xor (Bool.xor u m₂) S₂ ∧ b3 = Bool.xor (Bool.xor u m₃) S₃ then
        invSqrt2 * invSqrt2 * invSqrt2 * signC (T₁ && u) * signC (T₂ && Bool.xor u m₂) * signC (T₃ && Bool.xor u m₃)
      else 0) := by
    intro u
    cases m₂ <;> cases m₃ <;> cases u <;> cases b1 <;> cases b2 <;> cases b3 <;>
      cases S₁ <;> cases S₂ <;> cases S₃ <;> simp <;> ring
  have hInv4 : invSqrt2 * (invSqrt2 * invSqrt2 * invSqrt2) = (1 / 2 : ℂ) * invSqrt2 * invSqrt2 := by
    calc invSqrt2 * (invSqrt2 * invSqrt2 * invSqrt2)
        = (invSqrt2 * invSqrt2) * invSqrt2 * invSqrt2 := by ring
      _ = (1 / 2 : ℂ) * invSqrt2 * invSqrt2 := by rw [invSqrt2_sq]
  have hFactorMul : ∀ c a1 a2 a3 a4 a5 : ℂ,
      c * a1 * a2 * a3 * a4 * a5 = c * (a1 * a2 * a3 * a4 * a5) := fun _ _ _ _ _ _ => by ring
  have hL0 : b1 = Bool.xor false S₁ ∧ b2 = Bool.xor (Bool.xor false m₂) S₂ ∧ b3 = Bool.xor (Bool.xor false m₃) S₃ ↔
      b1 = S₁ ∧ b2 = Bool.xor S₂ m₂ ∧ b3 = Bool.xor S₃ m₃ := by
    cases b1 <;> cases b2 <;> cases b3 <;> cases S₁ <;> cases S₂ <;> cases S₃ <;> cases m₂ <;> cases m₃ <;> decide
  have hL1 : b1 = Bool.xor true S₁ ∧ b2 = Bool.xor (Bool.xor true m₂) S₂ ∧ b3 = Bool.xor (Bool.xor true m₃) S₃ ↔
      b1 = !S₁ ∧ b2 = !(Bool.xor S₂ m₂) ∧ b3 = !(Bool.xor S₃ m₃) := by
    cases b1 <;> cases b2 <;> cases b3 <;> cases S₁ <;> cases S₂ <;> cases S₃ <;> cases m₂ <;> cases m₃ <;> decide
  have h0Simp :
      (invSqrt2 * signC (m₀ && false) * (if false = Bool.xor false m₂ then (1 : ℂ) else 0) *
          (if false = Bool.xor false m₃ then 1 else 0) *
          (if b1 = Bool.xor false S₁ then invSqrt2 * signC (T₁ && false) else 0) *
          (if b2 = Bool.xor false S₂ then invSqrt2 * signC (T₂ && false) else 0) *
          (if b3 = Bool.xor false S₃ then invSqrt2 * signC (T₃ && false) else 0) +
        invSqrt2 * signC (m₀ && false) * (if false = Bool.xor false m₂ then 1 else 0) *
          (if true = Bool.xor false m₃ then 1 else 0) *
          (if b1 = Bool.xor false S₁ then invSqrt2 * signC (T₁ && false) else 0) *
          (if b2 = Bool.xor false S₂ then invSqrt2 * signC (T₂ && false) else 0) *
          (if b3 = Bool.xor true S₃ then invSqrt2 * signC (T₃ && true) else 0)) +
      (invSqrt2 * signC (m₀ && false) * (if true = Bool.xor false m₂ then 1 else 0) *
          (if false = Bool.xor false m₃ then 1 else 0) *
          (if b1 = Bool.xor false S₁ then invSqrt2 * signC (T₁ && false) else 0) *
          (if b2 = Bool.xor true S₂ then invSqrt2 * signC (T₂ && true) else 0) *
          (if b3 = Bool.xor false S₃ then invSqrt2 * signC (T₃ && false) else 0) +
        invSqrt2 * signC (m₀ && false) * (if true = Bool.xor false m₂ then 1 else 0) *
          (if true = Bool.xor false m₃ then 1 else 0) *
          (if b1 = Bool.xor false S₁ then invSqrt2 * signC (T₁ && false) else 0) *
          (if b2 = Bool.xor true S₂ then invSqrt2 * signC (T₂ && true) else 0) *
          (if b3 = Bool.xor true S₃ then invSqrt2 * signC (T₃ && true) else 0)) =
      invSqrt2 * signC (m₀ && false) *
        (if b1 = S₁ ∧ b2 = Bool.xor S₂ m₂ ∧ b3 = Bool.xor S₃ m₃ then
          invSqrt2 * invSqrt2 * invSqrt2 * signC (T₁ && false) * signC (T₂ && Bool.xor false m₂) * signC (T₃ && Bool.xor false m₃)
        else 0) := by
    rw [hFactorMul, hFactorMul, hFactorMul, hFactorMul, ← mul_add, ← mul_add, ← mul_add, hTerm false]
    simp only [hL0]
  have h1Simp :
      (invSqrt2 * signC (m₀ && true) * (if false = Bool.xor true m₂ then (1 : ℂ) else 0) *
          (if false = Bool.xor true m₃ then 1 else 0) *
          (if b1 = Bool.xor true S₁ then invSqrt2 * signC (T₁ && true) else 0) *
          (if b2 = Bool.xor false S₂ then invSqrt2 * signC (T₂ && false) else 0) *
          (if b3 = Bool.xor false S₃ then invSqrt2 * signC (T₃ && false) else 0) +
        invSqrt2 * signC (m₀ && true) * (if false = Bool.xor true m₂ then 1 else 0) *
          (if true = Bool.xor true m₃ then 1 else 0) *
          (if b1 = Bool.xor true S₁ then invSqrt2 * signC (T₁ && true) else 0) *
          (if b2 = Bool.xor false S₂ then invSqrt2 * signC (T₂ && false) else 0) *
          (if b3 = Bool.xor true S₃ then invSqrt2 * signC (T₃ && true) else 0)) +
      (invSqrt2 * signC (m₀ && true) * (if true = Bool.xor true m₂ then 1 else 0) *
          (if false = Bool.xor true m₃ then 1 else 0) *
          (if b1 = Bool.xor true S₁ then invSqrt2 * signC (T₁ && true) else 0) *
          (if b2 = Bool.xor true S₂ then invSqrt2 * signC (T₂ && true) else 0) *
          (if b3 = Bool.xor false S₃ then invSqrt2 * signC (T₃ && false) else 0) +
        invSqrt2 * signC (m₀ && true) * (if true = Bool.xor true m₂ then 1 else 0) *
          (if true = Bool.xor true m₃ then 1 else 0) *
          (if b1 = Bool.xor true S₁ then invSqrt2 * signC (T₁ && true) else 0) *
          (if b2 = Bool.xor true S₂ then invSqrt2 * signC (T₂ && true) else 0) *
          (if b3 = Bool.xor true S₃ then invSqrt2 * signC (T₃ && true) else 0)) =
      invSqrt2 * signC (m₀ && true) *
        (if b1 = !S₁ ∧ b2 = !(Bool.xor S₂ m₂) ∧ b3 = !(Bool.xor S₃ m₃) then
          invSqrt2 * invSqrt2 * invSqrt2 * signC (T₁ && true) * signC (T₂ && Bool.xor true m₂) * signC (T₃ && Bool.xor true m₃)
        else 0) := by
    rw [hFactorMul, hFactorMul, hFactorMul, hFactorMul, ← mul_add, ← mul_add, ← mul_add, hTerm true]
    simp only [hL1]
  rw [h0Simp, h1Simp]
  have hPh0 : signC (m₀ && false) * signC (T₁ && false) * signC (T₂ && Bool.xor false m₂) * signC (T₃ && Bool.xor false m₃) =
      φ := by
    dsimp [φ]; cases m₀ <;> cases T₁ <;> cases T₂ <;> cases T₃ <;> cases m₂ <;> cases m₃ <;> simp [signC]
  have hPh1 : signC (m₀ && true) * signC (T₁ && true) * signC (T₂ && Bool.xor true m₂) * signC (T₃ && Bool.xor true m₃) =
      φ * signC (Bool.xor (Bool.xor T₁ m₀) (Bool.xor T₂ T₃)) := by
    dsimp [φ]; cases m₀ <;> cases T₁ <;> cases T₂ <;> cases T₃ <;> cases m₂ <;> cases m₃ <;> simp [signC]
  by_cases hC0 : b1 = S₁ ∧ b2 = Bool.xor S₂ m₂ ∧ b3 = Bool.xor S₃ m₃
  · have hNC1 : ¬ (b1 = !S₁ ∧ b2 = !(Bool.xor S₂ m₂) ∧ b3 = !(Bool.xor S₃ m₃)) := by
      intro hn; rw [hC0.1] at hn; cases S₁ <;> simp at hn
    simp only [if_pos hC0, if_neg hNC1, mul_zero, add_zero, mul_one]
    have hEq0 : invSqrt2 * signC (m₀ && false) *
          (invSqrt2 * invSqrt2 * invSqrt2 * signC (T₁ && false) *
            signC (T₂ && Bool.xor false m₂) * signC (T₃ && Bool.xor false m₃)) =
        (1 / 2 : ℂ) * invSqrt2 * φ * invSqrt2 := by
      calc invSqrt2 * signC (m₀ && false) *
            (invSqrt2 * invSqrt2 * invSqrt2 * signC (T₁ && false) *
              signC (T₂ && Bool.xor false m₂) * signC (T₃ && Bool.xor false m₃))
          = (invSqrt2 * (invSqrt2 * invSqrt2 * invSqrt2)) *
              (signC (m₀ && false) * signC (T₁ && false) *
                signC (T₂ && Bool.xor false m₂) * signC (T₃ && Bool.xor false m₃)) := by ring
        _ = ((1 / 2 : ℂ) * invSqrt2 * invSqrt2) * φ := by rw [hInv4, hPh0]
        _ = (1 / 2 : ℂ) * invSqrt2 * φ * invSqrt2 := by ring
    exact hEq0
  · by_cases hC1 : b1 = !S₁ ∧ b2 = !(Bool.xor S₂ m₂) ∧ b3 = !(Bool.xor S₃ m₃)
    · simp only [if_neg hC0, if_pos hC1, mul_zero, zero_add, mul_one]
      have hEq1 : invSqrt2 * signC (m₀ && true) *
            (invSqrt2 * invSqrt2 * invSqrt2 * signC (T₁ && true) *
              signC (T₂ && Bool.xor true m₂) * signC (T₃ && Bool.xor true m₃)) =
          (1 / 2 : ℂ) * invSqrt2 * φ * (invSqrt2 * signC (Bool.xor (Bool.xor T₁ m₀) (Bool.xor T₂ T₃))) := by
        calc invSqrt2 * signC (m₀ && true) *
              (invSqrt2 * invSqrt2 * invSqrt2 * signC (T₁ && true) *
                signC (T₂ && Bool.xor true m₂) * signC (T₃ && Bool.xor true m₃))
            = (invSqrt2 * (invSqrt2 * invSqrt2 * invSqrt2)) *
                (signC (m₀ && true) * signC (T₁ && true) *
                  signC (T₂ && Bool.xor true m₂) * signC (T₃ && Bool.xor true m₃)) := by ring
          _ = ((1 / 2 : ℂ) * invSqrt2 * invSqrt2) *
                (φ * signC (Bool.xor (Bool.xor T₁ m₀) (Bool.xor T₂ T₃))) := by rw [hInv4, hPh1]
          _ = (1 / 2 : ℂ) * invSqrt2 * φ *
                (invSqrt2 * signC (Bool.xor (Bool.xor T₁ m₀) (Bool.xor T₂ T₃))) := by ring
      exact hEq1
    · simp only [if_neg hC0, if_neg hC1]
      simp

/-- **Exact 6-Qubit Hub GHZ Fusion Theorem (`hub_ghz_fusion_six_qubit_exact`):**
The 3-qubit GHZ-decoding unitary (`CNOT_{h1→h2}`, `CNOT_{h1→h3}`, `H_{h1}`) on the three
hub qubits produces every outcome `(m₀, m₂, m₃)` with exact probability `1 / 8` and leaves
the endpoints `(p₁, p₂, p₃)` in `invSqrt2 * (1 / 2) * φ * pauliFramedGHZVec S₁ T₁ S₂ T₂ S₃ T₃ m₀ m₂ m₃`
with `‖φ‖ = 1`. -/
theorem hub_ghz_fusion_six_qubit_exact (S₁ T₁ S₂ T₂ S₃ T₃ m₀ m₂ m₃ : Bool) :
    ∃ φ : ℂ, Complex.normSq φ = 1 ∧
      (∀ p1 p2 p3 : Fin 2,
        hubGHZFusionPostVec S₁ T₁ S₂ T₂ S₃ T₃ m₀ m₂ m₃ (p1, (p2, p3)) =
          ((1 / 2 : ℂ) * invSqrt2) * φ *
            pauliFramedGHZVec S₁ T₁ S₂ T₂ S₃ T₃ m₀ m₂ m₃ (p1, (p2, p3))) ∧
      (∑ p1 : Fin 2, ∑ p2 : Fin 2, ∑ p3 : Fin 2,
        Complex.normSq (hubGHZFusionPostVec S₁ T₁ S₂ T₂ S₃ T₃ m₀ m₂ m₃ (p1, (p2, p3)))) =
        (1 / 8 : ℝ) := by
  let φ : ℂ := signC (Bool.xor (T₂ && m₂) (T₃ && m₃))
  refine ⟨φ, signC_normSq _, hubGHZFusionPostVec_apply S₁ T₁ S₂ T₂ S₃ T₃ m₀ m₂ m₃, ?_⟩
  have hProb : ∀ b1 b2 b3 : Bool,
      Complex.normSq (hubGHZFusionPostVec S₁ T₁ S₂ T₂ S₃ T₃ m₀ m₂ m₃
        (finOfBool b1, (finOfBool b2, finOfBool b3))) =
      if b1 = S₁ ∧ b2 = Bool.xor S₂ m₂ ∧ b3 = Bool.xor S₃ m₃ then (1 / 16 : ℝ)
      else if b1 = !S₁ ∧ b2 = !(Bool.xor S₂ m₂) ∧ b3 = !(Bool.xor S₃ m₃) then (1 / 16 : ℝ)
      else 0 := by
    intro b1 b2 b3
    rw [hubGHZFusionPostVec_apply S₁ T₁ S₂ T₂ S₃ T₃ m₀ m₂ m₃, pauliFramedGHZVec_apply]
    have hQuarter : Complex.normSq (1 / 2 : ℂ) = (1 / 4 : ℝ) := by
      norm_num [Complex.normSq_ofReal]
    by_cases hC0 : b1 = S₁ ∧ b2 = Bool.xor S₂ m₂ ∧ b3 = Bool.xor S₃ m₃
    · have hNC1 : ¬ (b1 = !S₁ ∧ b2 = !(Bool.xor S₂ m₂) ∧ b3 = !(Bool.xor S₃ m₃)) := by
        intro hn; rw [hC0.1] at hn; cases S₁ <;> simp at hn
      simp only [if_pos hC0, if_neg hNC1, mul_zero, add_zero, mul_one]
      simp only [Complex.normSq_mul, hQuarter, signC_normSq, normSq_invSqrt2]
      norm_num
    · by_cases hC1 : b1 = !S₁ ∧ b2 = !(Bool.xor S₂ m₂) ∧ b3 = !(Bool.xor S₃ m₃)
      · simp only [if_neg hC0, if_pos hC1, zero_add, mul_one]
        simp only [Complex.normSq_mul, hQuarter, signC_normSq, normSq_invSqrt2]
        norm_num
      · simp only [if_neg hC0, if_neg hC1, mul_zero, add_zero]
        simp
  simp only [Fin.sum_univ_two]
  change
    (Complex.normSq (hubGHZFusionPostVec S₁ T₁ S₂ T₂ S₃ T₃ m₀ m₂ m₃ (finOfBool false, (finOfBool false, finOfBool false))) +
     Complex.normSq (hubGHZFusionPostVec S₁ T₁ S₂ T₂ S₃ T₃ m₀ m₂ m₃ (finOfBool false, (finOfBool false, finOfBool true))) +
     (Complex.normSq (hubGHZFusionPostVec S₁ T₁ S₂ T₂ S₃ T₃ m₀ m₂ m₃ (finOfBool false, (finOfBool true, finOfBool false))) +
      Complex.normSq (hubGHZFusionPostVec S₁ T₁ S₂ T₂ S₃ T₃ m₀ m₂ m₃ (finOfBool false, (finOfBool true, finOfBool true))))) +
    (Complex.normSq (hubGHZFusionPostVec S₁ T₁ S₂ T₂ S₃ T₃ m₀ m₂ m₃ (finOfBool true, (finOfBool false, finOfBool false))) +
     Complex.normSq (hubGHZFusionPostVec S₁ T₁ S₂ T₂ S₃ T₃ m₀ m₂ m₃ (finOfBool true, (finOfBool false, finOfBool true))) +
     (Complex.normSq (hubGHZFusionPostVec S₁ T₁ S₂ T₂ S₃ T₃ m₀ m₂ m₃ (finOfBool true, (finOfBool true, finOfBool false))) +
      Complex.normSq (hubGHZFusionPostVec S₁ T₁ S₂ T₂ S₃ T₃ m₀ m₂ m₃ (finOfBool true, (finOfBool true, finOfBool true))))) = 1 / 8
  rw [hProb false false false, hProb false false true, hProb false true false, hProb false true true,
      hProb true false false, hProb true false true, hProb true true false, hProb true true true]
  cases S₁ <;> cases Bool.xor S₂ m₂ <;> cases Bool.xor S₃ m₃ <;> norm_num

/-! ## Section 5: Arbitrary-Length Path Swapping Induction -/

theorem xorList_append (xs ys : List Bool) :
    xorList (xs ++ ys) = Bool.xor (xorList xs) (xorList ys) := by
  induction xs with
  | nil => simp [xorList]
  | cons a rest ih =>
    simp only [List.cons_append, xorList, ih, Bool.xor_assoc]

/-- Single Bell-swapping step extending a 2-qubit state `ψ` across a fresh `|Φ⁺⟩` Bell pair. -/
noncomputable def swapStepVec (ψ : (Fin 2 × Fin 2) → ℂ) (s t : Bool) : (Fin 2 × Fin 2) → ℂ :=
  fun (q1, q4) =>
    ∑ i2 : Fin 2, ∑ i3 : Fin 2,
      hadamardMat (finOfBool t) i2 *
      cnotMat (i2, finOfBool s) (i2, i3) *
      ψ (q1, i2) *
      framedBellLeftVec false false (i3, q4)

/-- Inductive statevector along a `k`-swap path (`k + 1` Bell edges) with swap outcomes `ss, ts`. -/
noncomputable def pathSwapState : (k : Nat) → (Fin k → Bool) → (Fin k → Bool) → (Fin 2 × Fin 2) → ℂ
  | 0, _, _ => framedBellRightVec false false
  | k + 1, ss, ts =>
      swapStepVec (pathSwapState k (fun i => ss i.castSucc) (fun i => ts i.castSucc))
        (ss (Fin.last k)) (ts (Fin.last k))

/-- Exact probability `(1/4)^k` of a `k`-swap outcome trajectory. -/
noncomputable def pathSwapProb (k : Nat) : ℝ := (1 / 4 : ℝ) ^ k

theorem path_swapping_exact_frame :
    ∀ (k : Nat) (ss ts : Fin k → Bool),
      (∃ φ : ℂ, Complex.normSq φ = 1 ∧
        ∀ q1 q4 : Fin 2,
          pathSwapState k ss ts (q1, q4) =
            ((1 / 2 : ℂ) ^ k) * φ *
              framedBellRightVec (xorList (List.ofFn ss)) (xorList (List.ofFn ts)) (q1, q4)) ∧
      (∑ q1 : Fin 2, ∑ q4 : Fin 2, Complex.normSq (pathSwapState k ss ts (q1, q4))) =
        pathSwapProb k ∧
      (∑ _ : Fin k → Bool, ∑ _ : Fin k → Bool, pathSwapProb k) = 1 := by
  intro k ss ts
  have hState : ∃ φ : ℂ, Complex.normSq φ = 1 ∧
      ∀ q1 q4 : Fin 2,
        pathSwapState k ss ts (q1, q4) =
          ((1 / 2 : ℂ) ^ k) * φ *
            framedBellRightVec (xorList (List.ofFn ss)) (xorList (List.ofFn ts)) (q1, q4) := by
    induction k with
    | zero =>
      refine ⟨1, Complex.normSq_one, fun q1 q4 => ?_⟩
      simp [pathSwapState, xorList]
    | succ m ih =>
      obtain ⟨φPrev, hNormPrev, hEqPrev⟩ := ih (fun i => ss i.castSucc) (fun i => ts i.castSucc)
      let SPrev := xorList (List.ofFn (fun i : Fin m => ss i.castSucc))
      let TPrev := xorList (List.ofFn (fun i : Fin m => ts i.castSucc))
      obtain ⟨φStep, hNormStep, hEqStep, _⟩ :=
        bell_swap_four_qubit_exact SPrev TPrev false false (ss (Fin.last m)) (ts (Fin.last m))
      refine ⟨φPrev * φStep, by rw [Complex.normSq_mul, hNormPrev, hNormStep, mul_one], fun q1 q4 => ?_⟩
      have hStepFactor :
          pathSwapState (m + 1) ss ts (q1, q4) =
          ((1 / 2 : ℂ) ^ m) * φPrev *
            bellSwapPostVec SPrev TPrev false false (ss (Fin.last m)) (ts (Fin.last m)) (q1, q4) := by
        dsimp [pathSwapState, swapStepVec, bellSwapPostVec]
        simp_rw [hEqPrev]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i2 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i3 _ => ?_
        ring
      rw [hStepFactor, hEqStep q1 q4]
      have hXorS : Bool.xor SPrev (Bool.xor false (ss (Fin.last m))) = xorList (List.ofFn ss) := by
        rw [List.ofFn_succ', List.concat_eq_append, xorList_append, Bool.false_xor]
        simp [SPrev, xorList]
      have hXorT : Bool.xor TPrev (Bool.xor false (ts (Fin.last m))) = xorList (List.ofFn ts) := by
        rw [List.ofFn_succ', List.concat_eq_append, xorList_append, Bool.false_xor]
        simp [TPrev, xorList]
      rw [hXorS, hXorT, pow_succ]
      ring
  refine ⟨hState, ?_, ?_⟩
  · obtain ⟨φ, hNorm, hEq⟩ := hState
    have hSumBell :
        (∑ q1 : Fin 2, ∑ q4 : Fin 2,
          Complex.normSq (framedBellRightVec (xorList (List.ofFn ss)) (xorList (List.ofFn ts)) (q1, q4))) =
        1 := by
      have hTerm : ∀ a b : Bool,
          Complex.normSq (framedBellRightVec (xorList (List.ofFn ss)) (xorList (List.ofFn ts))
            (finOfBool a, finOfBool b)) =
          if b = Bool.xor a (xorList (List.ofFn ss)) then (1 / 2 : ℝ) else 0 := by
        intro a b
        rw [framedBellRightVec_apply]
        by_cases heq : b = Bool.xor a (xorList (List.ofFn ss))
        · simp [heq, Complex.normSq_mul, normSq_invSqrt2, signC_normSq]
        · simp [heq]
      simp only [Fin.sum_univ_two]
      change Complex.normSq (framedBellRightVec (xorList (List.ofFn ss)) (xorList (List.ofFn ts))
            (finOfBool false, finOfBool false)) +
          Complex.normSq (framedBellRightVec (xorList (List.ofFn ss)) (xorList (List.ofFn ts))
            (finOfBool false, finOfBool true)) +
          (Complex.normSq (framedBellRightVec (xorList (List.ofFn ss)) (xorList (List.ofFn ts))
            (finOfBool true, finOfBool false)) +
           Complex.normSq (framedBellRightVec (xorList (List.ofFn ss)) (xorList (List.ofFn ts))
            (finOfBool true, finOfBool true))) = 1
      rw [hTerm false false, hTerm false true, hTerm true false, hTerm true true]
      cases xorList (List.ofFn ss) <;> norm_num
    have hFactor :
        (∑ q1 : Fin 2, ∑ q4 : Fin 2, Complex.normSq (pathSwapState k ss ts (q1, q4))) =
        (1 / 4 : ℝ) ^ k *
          (∑ q1 : Fin 2, ∑ q4 : Fin 2,
            Complex.normSq (framedBellRightVec (xorList (List.ofFn ss)) (xorList (List.ofFn ts)) (q1, q4))) := by
      simp_rw [hEq, Complex.normSq_mul, map_pow, hNorm, mul_one]
      have hHalf : Complex.normSq (1 / 2 : ℂ) = (1 / 4 : ℝ) := by
        norm_num [Complex.normSq_ofReal]
      simp_rw [hHalf, ← Finset.mul_sum]
    rw [hFactor, hSumBell, mul_one]
    rfl
  · dsimp [pathSwapProb]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    calc ((2 : ℝ) ^ k) * (((2 : ℝ) ^ k) * (1 / 4 : ℝ) ^ k)
        = (((2 : ℝ) ^ k * (2 : ℝ) ^ k) * (1 / 4 : ℝ) ^ k) := by ring
      _ = (((2 : ℝ) * 2) ^ k * (1 / 4 : ℝ) ^ k) := by rw [← mul_pow]
      _ = ((2 : ℝ) * 2 * (1 / 4 : ℝ)) ^ k := by rw [← mul_pow]
      _ = 1 ^ k := by norm_num
      _ = 1 := one_pow k

end QuantumShallowAdvantage