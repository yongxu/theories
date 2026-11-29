import QuantumOperatorLayer.QuantumOperatorBase
import Becoming.OplaxHistory
import ObservationalFidelity

/-!
# Quantum Entanglement Blindness & Three-Layer Separation (`BellBlindness`)

`Worker M3a`, 26 November 2026. Formalizes Capability 3 (`R3.3`) of the
finite-dimensional non-commutative operator algebra layer (`QuantumOperatorLayer`):

1. **Bipartite `Fin 2 × Fin 2` Bell States & Partial Traces:**
   - `bellPhiPlus`, `bellPhiMinus : DensityState (Fin 2 × Fin 2)` (with exact rational entries `±1/2`, `0`),
   - `partialTraceA`, `partialTraceB` (with PSD, trace-preservation, and tensor expectation identities),
   - `bellPauliX`, `bellPauliZ` (matching `IncompatibleObservables` conventions without import cycles).
2. **Proposition 3A (`bell_local_marginals_blind_and_global_orthogonal`):**
   - Both `bellPhiPlus` and `bellPhiMinus` have maximally mixed local marginals `(1/2) • 1` on both
     subsystems (`traceDist = 0` locally, and identical single-party expectations for all `O_A`, `O_B`),
   - Identical computational-basis (`Z ⊗ Z`) classical joint distribution `ObservationalFidelity.diagLift ObservationalFidelity.fairBool`,
     contrasting with `ObservationalFidelity.joint_marginal_not_implies_joint_dist`,
   - Globally orthogonal `(bellPhiPlus.mat * bellPhiMinus.mat).trace = 0` with maximal trace distance
     `traceNormSplit (bellPhiPlus.mat - bellPhiMinus.mat) = 2` (`traceDist bellPhiPlus bellPhiMinus = 1`).
3. **Proposition 3B (`lhv_chsh_le_two`, `separable_chsh_le_two`, `bell_chsh_eq_two_sqrt_two`, `bell_not_separable`):**
   - Classical LHV bound `|∑ p(λ) (a₀b₀ + a₀b₁ + a₁b₀ - a₁b₁)| ≤ 2`,
   - Separable quantum bound `|Tr(ρ_sep * S_CHSH).re| ≤ 2` for arbitrary finite convex mixtures of product states,
   - CHSH value `(Tr(bellPhiPlus.mat * bellChshOp)).re = 2 * Real.sqrt 2 > 2` at one Bell state with the
     standard CHSH observables (the quantum upper bound `2 * Real.sqrt 2` is not proved), with explicit
     Hermitian involution certificates `A₀² = A₁² = B₀² = B₁² = 1`,
   - Non-separability proof `¬ IsSeparable bellPhiPlus` (and `¬ IsSeparable bellPhiMinus`).
4. **Proposition 3C (`three_layer_blindness_separation`):**
   - Directly joins Layer 1 (`Becoming.OplaxHistory.C2CoupledAlignmentWitness.c2_coupled_fiber_split`),
     Layer 2 (`ObservationalFidelity.zero_tv_does_not_prevent_fiber_viability_split`), and Layer 3
     (`bell_local_marginals_blind_and_global_orthogonal` + `bell_not_separable` + `separable_chsh_le_two`),
     separating universal 3-layer blindness & data processing from commutative-only LHV/CHSH `≤ 2` laws.
-/

namespace QuantumOperatorLayer

open scoped Matrix Kronecker BigOperators

/-! ## Section 1: Local Bipartite Pauli Matrices, Partial Traces, and Bell States -/

/-- Local Pauli-X observable `!![0, 1; 1, 0]` (matching `IncompatibleObservables` conventions). -/
def bellPauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- Local Pauli-Z observable `!![1, 0; 0, -1]` (matching `IncompatibleObservables` conventions). -/
def bellPauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

theorem bellPauliX_isHermitian : IsHermitian bellPauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bellPauliX, Matrix.conjTranspose_apply]

theorem bellPauliZ_isHermitian : IsHermitian bellPauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bellPauliZ, Matrix.conjTranspose_apply]

theorem bellPauliX_sq : bellPauliX * bellPauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bellPauliX, Matrix.mul_apply]

theorem bellPauliZ_sq : bellPauliZ * bellPauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bellPauliZ, Matrix.mul_apply]

theorem bellPauliZ_mul_X_add_X_mul_Z :
    bellPauliZ * bellPauliX + bellPauliX * bellPauliZ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bellPauliZ, bellPauliX]

/-- Partial trace over the first subsystem `A`: `(Tr_A M)_{j, j'} = ∑ i, M (i, j) (i, j')`. -/
noncomputable def partialTraceA {m n : Type*} [Fintype m]
    (M : Matrix (m × n) (m × n) ℂ) : Matrix n n ℂ :=
  Matrix.of fun j j' => ∑ i : m, M (i, j) (i, j')

/-- Partial trace over the second subsystem `B`: `(Tr_B M)_{i, i'} = ∑ j, M (i, j) (i', j)`. -/
noncomputable def partialTraceB {m n : Type*} [Fintype n]
    (M : Matrix (m × n) (m × n) ℂ) : Matrix m m ℂ :=
  Matrix.of fun i i' => ∑ j : n, M (i, j) (i', j)

theorem partialTraceA_isHermitian {m n : Type*} [Fintype m] {M : Matrix (m × n) (m × n) ℂ}
    (hM : IsHermitian M) : IsHermitian (partialTraceA M) := by
  ext j j'
  simp only [partialTraceA, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (hM.apply_conj (i, j') (i, j)).symm

theorem partialTraceB_isHermitian {m n : Type*} [Fintype n] {M : Matrix (m × n) (m × n) ℂ}
    (hM : IsHermitian M) : IsHermitian (partialTraceB M) := by
  ext i i'
  simp only [partialTraceB, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (hM.apply_conj (i', j) (i, j)).symm

theorem partialTraceA_psd {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {M : Matrix (m × n) (m × n) ℂ} (hM : IsPosSemidef M) :
    IsPosSemidef (partialTraceA M) := by
  refine ⟨partialTraceA_isHermitian hM.1, fun v => ?_⟩
  let embed : m → (m × n → ℂ) := fun i₀ ab => if ab.1 = i₀ then v ab.2 else 0
  have hsum : star v ⬝ᵥ (partialTraceA M *ᵥ v) =
      ∑ i₀ : m, star (embed i₀) ⬝ᵥ (M *ᵥ embed i₀) := by
    simp only [dotProduct, Matrix.mulVec, partialTraceA, Matrix.of_apply]
    calc
      ∑ j : n, star (v j) * ∑ j' : n, (∑ i₀ : m, M (i₀, j) (i₀, j')) * v j'
          = ∑ j : n, ∑ i₀ : m, star (v j) * ∑ j' : n, M (i₀, j) (i₀, j') * v j' := by
        refine Finset.sum_congr rfl fun j _ => ?_
        calc
          star (v j) * ∑ j' : n, (∑ i₀ : m, M (i₀, j) (i₀, j')) * v j'
              = ∑ j' : n, ∑ i₀ : m, star (v j) * (M (i₀, j) (i₀, j') * v j') := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j' _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
          _ = ∑ i₀ : m, ∑ j' : n, star (v j) * (M (i₀, j) (i₀, j') * v j') := Finset.sum_comm
          _ = ∑ i₀ : m, star (v j) * ∑ j' : n, M (i₀, j) (i₀, j') * v j' := by
            simp_rw [← Finset.mul_sum]
      _ = ∑ i₀ : m, ∑ j : n, star (v j) * ∑ j' : n, M (i₀, j) (i₀, j') * v j' :=
        Finset.sum_comm
      _ = ∑ i₀ : m, ∑ ab : m × n, star (embed i₀ ab) * ∑ ab' : m × n, M ab ab' * embed i₀ ab' := by
        refine Finset.sum_congr rfl fun i₀ _ => ?_
        rw [Fintype.sum_prod_type]
        symm
        rw [Finset.sum_eq_single i₀]
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp only [embed, ↓reduceIte]
          congr 1
          rw [Fintype.sum_prod_type, Finset.sum_eq_single i₀]
          · simp
          · intro a _ ha; simp [ha]
          · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
        · intro a _ ha
          refine Finset.sum_eq_zero fun j _ => ?_
          simp [embed, ha]
        · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  rw [hsum, Complex.re_sum]
  exact Finset.sum_nonneg fun i₀ _ => hM.2 (embed i₀)

theorem partialTraceB_psd {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M : Matrix (m × n) (m × n) ℂ} (hM : IsPosSemidef M) :
    IsPosSemidef (partialTraceB M) := by
  refine ⟨partialTraceB_isHermitian hM.1, fun v => ?_⟩
  let embed : n → (m × n → ℂ) := fun j₀ ab => if ab.2 = j₀ then v ab.1 else 0
  have hsum : star v ⬝ᵥ (partialTraceB M *ᵥ v) =
      ∑ j₀ : n, star (embed j₀) ⬝ᵥ (M *ᵥ embed j₀) := by
    simp only [dotProduct, Matrix.mulVec, partialTraceB, Matrix.of_apply]
    calc
      ∑ i : m, star (v i) * ∑ i' : m, (∑ j₀ : n, M (i, j₀) (i', j₀)) * v i'
          = ∑ i : m, ∑ j₀ : n, star (v i) * ∑ i' : m, M (i, j₀) (i', j₀) * v i' := by
        refine Finset.sum_congr rfl fun i _ => ?_
        calc
          star (v i) * ∑ i' : m, (∑ j₀ : n, M (i, j₀) (i', j₀)) * v i'
              = ∑ i' : m, ∑ j₀ : n, star (v i) * (M (i, j₀) (i', j₀) * v i') := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i' _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
          _ = ∑ j₀ : n, ∑ i' : m, star (v i) * (M (i, j₀) (i', j₀) * v i') := Finset.sum_comm
          _ = ∑ j₀ : n, star (v i) * ∑ i' : m, M (i, j₀) (i', j₀) * v i' := by
            simp_rw [← Finset.mul_sum]
      _ = ∑ j₀ : n, ∑ i : m, star (v i) * ∑ i' : m, M (i, j₀) (i', j₀) * v i' :=
        Finset.sum_comm
      _ = ∑ j₀ : n, ∑ ab : m × n, star (embed j₀ ab) * ∑ ab' : m × n, M ab ab' * embed j₀ ab' := by
        refine Finset.sum_congr rfl fun j₀ _ => ?_
        symm
        calc
          ∑ ab : m × n, star (embed j₀ ab) * ∑ ab' : m × n, M ab ab' * embed j₀ ab'
              = ∑ i : m, ∑ j : n, star (embed j₀ (i, j)) * ∑ ab' : m × n, M (i, j) ab' * embed j₀ ab' :=
            Fintype.sum_prod_type _
          _ = ∑ j : n, ∑ i : m, star (embed j₀ (i, j)) * ∑ ab' : m × n, M (i, j) ab' * embed j₀ ab' :=
            Finset.sum_comm
          _ = ∑ i : m, star (v i) * ∑ i' : m, M (i, j₀) (i', j₀) * v i' := by
            rw [Finset.sum_eq_single j₀]
            · refine Finset.sum_congr rfl fun i _ => ?_
              simp only [embed, ↓reduceIte]
              congr 1
              calc
                ∑ ab' : m × n, M (i, j₀) ab' * embed j₀ ab'
                    = ∑ i' : m, ∑ j' : n, M (i, j₀) (i', j') * embed j₀ (i', j') :=
                  Fintype.sum_prod_type _
                _ = ∑ j' : n, ∑ i' : m, M (i, j₀) (i', j') * embed j₀ (i', j') := Finset.sum_comm
                _ = ∑ i' : m, M (i, j₀) (i', j₀) * v i' := by
                  rw [Finset.sum_eq_single j₀]
                  · simp [embed]
                  · intro b _ hb; refine Finset.sum_eq_zero fun i' _ => by simp [embed, hb]
                  · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
            · intro b _ hb
              refine Finset.sum_eq_zero fun i _ => ?_
              simp [embed, hb]
            · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  rw [hsum, Complex.re_sum]
  exact Finset.sum_nonneg fun j₀ _ => hM.2 (embed j₀)

theorem partialTraceA_trace {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix (m × n) (m × n) ℂ) : (partialTraceA M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTraceA, Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem partialTraceB_trace {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix (m × n) (m × n) ℂ) : (partialTraceB M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTraceB, Matrix.of_apply, Fintype.sum_prod_type]

/-- Partial trace `Tr_A` lifted to `DensityState`. -/
noncomputable def partialTraceA_density {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : DensityState (m × n)) : DensityState n where
  mat := partialTraceA ρ.mat
  psd := partialTraceA_psd ρ.psd
  trace_one := by rw [partialTraceA_trace, ρ.trace_one]

/-- Partial trace `Tr_B` lifted to `DensityState`. -/
noncomputable def partialTraceB_density {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : DensityState (m × n)) : DensityState m where
  mat := partialTraceB ρ.mat
  psd := partialTraceB_psd ρ.psd
  trace_one := by rw [partialTraceB_trace, ρ.trace_one]

theorem trace_kronecker_left {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (O_A : Matrix m m ℂ) (M : Matrix (m × n) (m × n) ℂ) :
    ((O_A ⊗ₖ (1 : Matrix n n ℂ)) * M).trace = (O_A * partialTraceB M).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker_apply,
    Matrix.one_apply, partialTraceB, Matrix.of_apply, Fintype.sum_prod_type]
  calc
    ∑ i : m, ∑ j : n, ∑ i' : m, ∑ j' : n,
        O_A i i' * (if j = j' then (1 : ℂ) else 0) * M (i', j') (i, j)
        = ∑ i : m, ∑ j : n, ∑ i' : m, O_A i i' * M (i', j) (i, j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [Ne.symm hj']
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    _ = ∑ i : m, ∑ i' : m, O_A i i' * ∑ j : n, M (i', j) (i, j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => by rw [Finset.mul_sum]

theorem trace_kronecker_right {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (O_B : Matrix n n ℂ) (M : Matrix (m × n) (m × n) ℂ) :
    (((1 : Matrix m m ℂ) ⊗ₖ O_B) * M).trace = (O_B * partialTraceA M).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker_apply,
    Matrix.one_apply, partialTraceA, Matrix.of_apply, Fintype.sum_prod_type]
  calc
    ∑ i : m, ∑ j : n, ∑ i' : m, ∑ j' : n,
        (if i = i' then (1 : ℂ) else 0) * O_B j j' * M (i', j') (i, j)
        = ∑ i : m, ∑ j : n, ∑ j' : n, O_B j j' * M (i, j') (i, j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [Ne.symm hi']
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    _ = ∑ j : n, ∑ j' : n, O_B j j' * ∑ i : m, M (i, j') (i, j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j' _ => by rw [Finset.mul_sum]

/-- Explicit matrix of the Bell state `|Φ⁺⟩⟨Φ⁺|` with rational entries `1/2` on `{(0,0), (1,1)}²`. -/
noncomputable def bellPhiPlusMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a b => if a.1 = a.2 ∧ b.1 = b.2 then (1 / 2 : ℂ) else 0

/-- Explicit matrix of the Bell state `|Φ⁻⟩⟨Φ⁻|` with rational entries `±1/2` on `{(0,0), (1,1)}²`. -/
noncomputable def bellPhiMinusMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a b =>
    if a.1 = a.2 ∧ b.1 = b.2 then (if a.1 = b.1 then (1 / 2 : ℂ) else (-1 / 2 : ℂ)) else 0

theorem bellPhiPlusMat_psd : IsPosSemidef bellPhiPlusMat := by
  refine ⟨?_, fun v => ?_⟩
  · ext ⟨i, j⟩ ⟨i', j'⟩
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      simp [bellPhiPlusMat, Matrix.conjTranspose_apply]
  · let z : ℂ := v (0, 0) + v (1, 1)
    have hq : star v ⬝ᵥ (bellPhiPlusMat *ᵥ v) = ((1 / 2 : ℝ) : ℂ) * (star z * z) := by
      simp only [dotProduct, Matrix.mulVec, bellPhiPlusMat, Matrix.of_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, z]
      norm_num
      ring
    rw [hq, Complex.re_ofReal_mul]
    have hzz : 0 ≤ (star z * z).re := by
      change 0 ≤ ((starRingEnd ℂ) z * z).re
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
    exact mul_nonneg (by norm_num) hzz

theorem bellPhiMinusMat_psd : IsPosSemidef bellPhiMinusMat := by
  refine ⟨?_, fun v => ?_⟩
  · ext ⟨i, j⟩ ⟨i', j'⟩
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      simp [bellPhiMinusMat, Matrix.conjTranspose_apply]
  · let z : ℂ := v (0, 0) - v (1, 1)
    have hq : star v ⬝ᵥ (bellPhiMinusMat *ᵥ v) = ((1 / 2 : ℝ) : ℂ) * (star z * z) := by
      simp only [dotProduct, Matrix.mulVec, bellPhiMinusMat, Matrix.of_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, z]
      norm_num
      ring
    rw [hq, Complex.re_ofReal_mul]
    have hzz : 0 ≤ (star z * z).re := by
      change 0 ≤ ((starRingEnd ℂ) z * z).re
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
    exact mul_nonneg (by norm_num) hzz

/-- Bell density state `ρ₊ = |Φ⁺⟩⟨Φ⁺|`. -/
noncomputable def bellPhiPlus : DensityState (Fin 2 × Fin 2) where
  mat := bellPhiPlusMat
  psd := bellPhiPlusMat_psd
  trace_one := by
    simp only [Matrix.trace, Matrix.diag_apply, bellPhiPlusMat, Matrix.of_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num

/-- Bell density state `ρ₋ = |Φ⁻⟩⟨Φ⁻|`. -/
noncomputable def bellPhiMinus : DensityState (Fin 2 × Fin 2) where
  mat := bellPhiMinusMat
  psd := bellPhiMinusMat_psd
  trace_one := by
    simp only [Matrix.trace, Matrix.diag_apply, bellPhiMinusMat, Matrix.of_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num

/-! ## Section 2: Proposition 3A — Local Marginal Blindness & Global Orthogonality -/

/-- Canonical map `Bool → Fin 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToFin2 (b : Bool) : Fin 2 :=
  if b then 1 else 0

/-- Canonical map `Fin 2 → Bool` (`0 ↦ false`, `1 ↦ true`). -/
def fin2ToBool (i : Fin 2) : Bool :=
  decide (i = 1)

theorem fin2ToBool_boolToFin2 (b : Bool) : fin2ToBool (boolToFin2 b) = b := by
  cases b <;> rfl

theorem boolToFin2_fin2ToBool (i : Fin 2) : boolToFin2 (fin2ToBool i) = i := by
  fin_cases i <;> rfl

/-- Equivalence `Bool ≃ Fin 2`. -/
def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun := boolToFin2
  invFun := fin2ToBool
  left_inv := fin2ToBool_boolToFin2
  right_inv := boolToFin2_fin2ToBool

/-- Computational-basis (`Z ⊗ Z`) classical joint distribution induced by a bipartite density state. -/
noncomputable def compBasisJointDist (ρ : DensityState (Fin 2 × Fin 2)) :
    ObservationalFidelity.FinDist (Bool × Bool) where
  w ab := (ρ.mat (boolToFin2 ab.1, boolToFin2 ab.2) (boolToFin2 ab.1, boolToFin2 ab.2)).re
  nonneg ab := ρ.psd.diag_nonneg (boolToFin2 ab.1, boolToFin2 ab.2)
  sum_eq_one := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, boolToFin2]
    have htr : ρ.mat.trace.re = 1 := ρ.trace_re
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.add_re] at htr
    simp only [Bool.false_eq_true, ↓reduceIte]
    linarith

theorem partialTraceA_bellPhiPlus :
    partialTraceA bellPhiPlus.mat = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext j j'
  fin_cases j <;> fin_cases j' <;>
    simp [partialTraceA, bellPhiPlus, bellPhiPlusMat, Fin.sum_univ_two]

theorem partialTraceA_bellPhiMinus :
    partialTraceA bellPhiMinus.mat = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext j j'
  fin_cases j <;> fin_cases j' <;>
    simp [partialTraceA, bellPhiMinus, bellPhiMinusMat, Fin.sum_univ_two]

theorem partialTraceB_bellPhiPlus :
    partialTraceB bellPhiPlus.mat = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i i'
  fin_cases i <;> fin_cases i' <;>
    simp [partialTraceB, bellPhiPlus, bellPhiPlusMat, Fin.sum_univ_two]

theorem partialTraceB_bellPhiMinus :
    partialTraceB bellPhiMinus.mat = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i i'
  fin_cases i <;> fin_cases i' <;>
    simp [partialTraceB, bellPhiMinus, bellPhiMinusMat, Fin.sum_univ_two]

theorem bell_trace_mul_zero : (bellPhiPlus.mat * bellPhiMinus.mat).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, bellPhiPlus, bellPhiMinus,
    bellPhiPlusMat, bellPhiMinusMat, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

theorem bell_traceNormSplit_eq_two :
    traceNormSplit (bellPhiPlus.mat - bellPhiMinus.mat) = 2 := by
  apply le_antisymm
  · have hle := traceNormSplit_le_of_split bellPhiPlus.psd bellPhiMinus.psd rfl
    rw [bellPhiPlus.trace_re, bellPhiMinus.trace_re] at hle
    linarith
  · let J : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := bellPhiPlus.mat - bellPhiMinus.mat
    have hJ_herm : IsHermitian J := bellPhiPlus.sub_isHermitian bellPhiMinus
    have hJ_sq : J * J = Matrix.diagonal (fun ab : Fin 2 × Fin 2 =>
        if ab.1 = ab.2 then (1 : ℂ) else 0) := by
      ext ⟨i, j⟩ ⟨i', j'⟩
      fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
        simp [J, Matrix.mul_apply, bellPhiPlus, bellPhiMinus, bellPhiPlusMat, bellPhiMinusMat,
          Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num
    have hJ_bound : IsPosSemidef (1 - J * J) := by
      have hdiag : 1 - J * J = Matrix.diagonal
          (fun ab : Fin 2 × Fin 2 => ((if ab.1 = ab.2 then (0 : ℝ) else 1 : ℝ) : ℂ)) := by
        rw [hJ_sq]
        ext a b
        by_cases hab : a = b
        · subst hab
          by_cases h12 : a.1 = a.2 <;> simp [h12]
        · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
      rw [hdiag]
      exact IsPosSemidef.diagonal fun ab => by split_ifs <;> norm_num
    have htr : (J * J).trace.re = 2 := by
      rw [hJ_sq]
      simp only [Matrix.trace_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two]
      norm_num
    have hle := traceNormSplit_le_abs_trace_of_pos_bound hJ_herm hJ_bound hJ_herm
    rw [htr] at hle
    simpa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using hle

theorem bell_traceDist_eq_one : traceDist bellPhiPlus bellPhiMinus = 1 := by
  rw [traceDist, bell_traceNormSplit_eq_two]
  norm_num

theorem bellPhiPlus_compBasisJointDist :
    compBasisJointDist bellPhiPlus = ObservationalFidelity.diagLift ObservationalFidelity.fairBool := by
  refine ObservationalFidelity.FinDist.ext fun ab => ?_
  rcases ab with ⟨a, b⟩
  cases a <;> cases b <;>
    simp [compBasisJointDist, ObservationalFidelity.diagLift, ObservationalFidelity.fairBool,
      boolToFin2, bellPhiPlus, bellPhiPlusMat]

theorem bellPhiMinus_compBasisJointDist :
    compBasisJointDist bellPhiMinus = ObservationalFidelity.diagLift ObservationalFidelity.fairBool := by
  refine ObservationalFidelity.FinDist.ext fun ab => ?_
  rcases ab with ⟨a, b⟩
  cases a <;> cases b <;>
    simp [compBasisJointDist, ObservationalFidelity.diagLift, ObservationalFidelity.fairBool,
      boolToFin2, bellPhiMinus, bellPhiMinusMat]

/-- **Proposition 3A (`bell_local_marginals_blind_and_global_orthogonal`):**
`bellPhiPlus` and `bellPhiMinus` have identical maximally mixed local marginals `(1/2) • 1`
(local trace distance `0` and identical single-party observable expectations) and identical
`Z ⊗ Z` classical joint distributions (`diagLift fairBool`), yet are globally orthogonal
with maximal trace distance `1` (`‖ρ₊ - ρ₋‖₁^split = 2`). -/
theorem bell_local_marginals_blind_and_global_orthogonal :
    partialTraceA bellPhiPlus.mat = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    partialTraceA bellPhiMinus.mat = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    partialTraceB bellPhiPlus.mat = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    partialTraceB bellPhiMinus.mat = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    traceDist (partialTraceA_density bellPhiPlus) (partialTraceA_density bellPhiMinus) = 0 ∧
    traceDist (partialTraceB_density bellPhiPlus) (partialTraceB_density bellPhiMinus) = 0 ∧
    (∀ O_A : Matrix (Fin 2) (Fin 2) ℂ,
      ((O_A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * bellPhiPlus.mat).trace =
        ((O_A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * bellPhiMinus.mat).trace) ∧
    (∀ O_B : Matrix (Fin 2) (Fin 2) ℂ,
      (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ O_B) * bellPhiPlus.mat).trace =
        (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ O_B) * bellPhiMinus.mat).trace) ∧
    compBasisJointDist bellPhiPlus = ObservationalFidelity.diagLift ObservationalFidelity.fairBool ∧
    compBasisJointDist bellPhiMinus = ObservationalFidelity.diagLift ObservationalFidelity.fairBool ∧
    (bellPhiPlus.mat * bellPhiMinus.mat).trace = 0 ∧
    traceNormSplit (bellPhiPlus.mat - bellPhiMinus.mat) = 2 ∧
    traceDist bellPhiPlus bellPhiMinus = 1 := by
  have htrA : partialTraceA_density bellPhiPlus = partialTraceA_density bellPhiMinus :=
    DensityState.ext (partialTraceA_bellPhiPlus.trans partialTraceA_bellPhiMinus.symm)
  have htrB : partialTraceB_density bellPhiPlus = partialTraceB_density bellPhiMinus :=
    DensityState.ext (partialTraceB_bellPhiPlus.trans partialTraceB_bellPhiMinus.symm)
  refine ⟨partialTraceA_bellPhiPlus, partialTraceA_bellPhiMinus, partialTraceB_bellPhiPlus,
    partialTraceB_bellPhiMinus, ?_, ?_, ?_, ?_, bellPhiPlus_compBasisJointDist,
    bellPhiMinus_compBasisJointDist, bell_trace_mul_zero, bell_traceNormSplit_eq_two,
    bell_traceDist_eq_one⟩
  · rw [htrA, traceDist_self]
  · rw [htrB, traceDist_self]
  · intro O_A
    rw [trace_kronecker_left, trace_kronecker_left, partialTraceB_bellPhiPlus, partialTraceB_bellPhiMinus]
  · intro O_B
    rw [trace_kronecker_right, trace_kronecker_right, partialTraceA_bellPhiPlus, partialTraceA_bellPhiMinus]

/-- Direct contrast with `ObservationalFidelity.joint_marginal_not_implies_joint_dist`:
both `bellPhiPlus` and `bellPhiMinus` collapse on `Z ⊗ Z` to `diagLift fairBool`
(at TV distance `1/2` from `uniformPairBool`), while differing globally by `traceDist = 1`. -/
theorem bell_compBasis_contrasts_joint_marginal :
    compBasisJointDist bellPhiPlus = ObservationalFidelity.diagLift ObservationalFidelity.fairBool ∧
    compBasisJointDist bellPhiMinus = ObservationalFidelity.diagLift ObservationalFidelity.fairBool ∧
    ObservationalFidelity.tvDist (compBasisJointDist bellPhiPlus) ObservationalFidelity.uniformPairBool =
      (1 / 2 : ℝ) ∧
    (∀ ν : ObservationalFidelity.FinDist (Bool × Bool),
      ObservationalFidelity.diagSupport ν →
      (1 / 2 : ℝ) ≤ ObservationalFidelity.tvDist ν ObservationalFidelity.uniformPairBool) ∧
    traceDist bellPhiPlus bellPhiMinus = 1 := by
  have htv : ObservationalFidelity.tvDist
      (ObservationalFidelity.diagLift ObservationalFidelity.fairBool)
      ObservationalFidelity.uniformPairBool = (1 / 2 : ℝ) := by
    unfold ObservationalFidelity.tvDist FiniteProb.tvDist
      ObservationalFidelity.diagLift ObservationalFidelity.fairBool ObservationalFidelity.uniformPairBool
    simp [Fintype.sum_prod_type]
    norm_num
  refine ⟨bellPhiPlus_compBasisJointDist, bellPhiMinus_compBasisJointDist, ?_,
    ObservationalFidelity.joint_marginal_not_implies_joint_dist.2, bell_traceDist_eq_one⟩
  rw [bellPhiPlus_compBasisJointDist, htv]

/-! ## Section 3: Proposition 3B — LHV / Separable CHSH ≤ 2 vs Bell 2√2 > 2 -/

theorem chsh_scalar_abs_le_two {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : |a₀| ≤ 1) (ha₁ : |a₁| ≤ 1) (hb₀ : |b₀| ≤ 1) (hb₁ : |b₁| ≤ 1) :
    |a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁| ≤ 2 := by
  have hfac : a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁ = a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁) := by ring
  rw [hfac]
  have htri : |a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁)| ≤ |a₀ * (b₀ + b₁)| + |a₁ * (b₀ - b₁)| :=
    abs_add_le _ _
  have hm1 : |a₀ * (b₀ + b₁)| ≤ |b₀ + b₁| := by
    rw [abs_mul]
    calc
      |a₀| * |b₀ + b₁| ≤ 1 * |b₀ + b₁| := mul_le_mul_of_nonneg_right ha₀ (abs_nonneg _)
      _ = |b₀ + b₁| := one_mul _
  have hm2 : |a₁ * (b₀ - b₁)| ≤ |b₀ - b₁| := by
    rw [abs_mul]
    calc
      |a₁| * |b₀ - b₁| ≤ 1 * |b₀ - b₁| := mul_le_mul_of_nonneg_right ha₁ (abs_nonneg _)
      _ = |b₀ - b₁| := one_mul _
  have hb0' := abs_le.mp hb₀
  have hb1' := abs_le.mp hb₁
  have hsum : |b₀ + b₁| + |b₀ - b₁| ≤ 2 := by
    rcases le_or_gt 0 (b₀ + b₁) with hpos | hneg <;> rcases le_or_gt 0 (b₀ - b₁) with hpos2 | hneg2
    · rw [abs_of_nonneg hpos, abs_of_nonneg hpos2]; linarith
    · rw [abs_of_nonneg hpos, abs_of_neg hneg2]; linarith
    · rw [abs_of_neg hneg, abs_of_nonneg hpos2]; linarith
    · rw [abs_of_neg hneg, abs_of_neg hneg2]; linarith
  linarith

/-- **Classical LHV Polytope Bound (`lhv_chsh_le_two`):**
Any finite distribution `p : FinDist Λ` over `[-1, 1]` response functions obeys CHSH `≤ 2`. -/
theorem lhv_chsh_le_two {Λ : Type*} [Fintype Λ]
    (p : ObservationalFidelity.FinDist Λ) (a₀ a₁ b₀ b₁ : Λ → ℝ)
    (ha₀ : ∀ l, |a₀ l| ≤ 1) (ha₁ : ∀ l, |a₁ l| ≤ 1)
    (hb₀ : ∀ l, |b₀ l| ≤ 1) (hb₁ : ∀ l, |b₁ l| ≤ 1) :
    |∑ l : Λ, p.w l * (a₀ l * b₀ l + a₀ l * b₁ l + a₁ l * b₀ l - a₁ l * b₁ l)| ≤ 2 := by
  calc
    |∑ l : Λ, p.w l * (a₀ l * b₀ l + a₀ l * b₁ l + a₁ l * b₀ l - a₁ l * b₁ l)|
        ≤ ∑ l : Λ, |p.w l * (a₀ l * b₀ l + a₀ l * b₁ l + a₁ l * b₀ l - a₁ l * b₁ l)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ l : Λ, p.w l * |a₀ l * b₀ l + a₀ l * b₁ l + a₁ l * b₀ l - a₁ l * b₁ l| := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [abs_mul, abs_of_nonneg (p.nonneg l)]
    _ ≤ ∑ l : Λ, p.w l * 2 := by
      refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
        (chsh_scalar_abs_le_two (ha₀ l) (ha₁ l) (hb₀ l) (hb₁ l)) (p.nonneg l)
    _ = (∑ l : Λ, p.w l) * 2 := (Finset.sum_mul _ _ _).symm
    _ = 2 := by rw [p.sum_eq_one, one_mul]

/-- General CHSH operator `A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁`. -/
def chshOp {m n : Type*} (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ) :
    Matrix (m × n) (m × n) ℂ :=
  A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁

theorem kronecker_smul_right_mat {m n : Type*} (c : ℂ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    A ⊗ₖ (c • B) = c • (A ⊗ₖ B) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp
  ring

theorem kronecker_add_right_mat {m n : Type*} (A : Matrix m m ℂ) (B₁ B₂ : Matrix n n ℂ) :
    A ⊗ₖ (B₁ + B₂) = A ⊗ₖ B₁ + A ⊗ₖ B₂ := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp
  ring

theorem kronecker_sub_right_mat {m n : Type*} (A : Matrix m m ℂ) (B₁ B₂ : Matrix n n ℂ) :
    A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp
  ring

theorem trace_mul_hermitian_im_zero {m : Type*} [Fintype m] [DecidableEq m]
    {σ : DensityState m} {A : Matrix m m ℂ} (hA : IsHermitian A) :
    (σ.mat * A).trace.im = 0 := by
  obtain ⟨L, hL⟩ := σ.psd.exists_gram
  rw [hL, Matrix.mul_assoc, Matrix.trace_mul_comm L (Lᴴ * A)]
  exact (hA.conj L).trace_im_zero

theorem abs_trace_mul_hermitian_le_one {m : Type*} [Fintype m] [DecidableEq m]
    (σ : DensityState m) {A : Matrix m m ℂ} (hA : IsHermitian A) (hBound : IsPosSemidef (1 - A * A)) :
    |(σ.mat * A).trace.re| ≤ 1 := by
  rw [Matrix.trace_mul_comm]
  have h := σ.psd.abs_trace_mul_le_trace hA hBound
  rwa [σ.trace_re] at h

theorem product_state_trace_kronecker_re {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (σA : DensityState m) (σB : DensityState n)
    {A : Matrix m m ℂ} (hA : IsHermitian A) {B : Matrix n n ℂ} (hB : IsHermitian B) :
    ((σA.mat ⊗ₖ σB.mat) * (A ⊗ₖ B)).trace.re = (σA.mat * A).trace.re * (σB.mat * B).trace.re := by
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Complex.mul_re,
    trace_mul_hermitian_im_zero hA, trace_mul_hermitian_im_zero hB, mul_zero, sub_zero]

/-- Separable quantum CHSH bound for bounded Hermitian observables (`IsPosSemidef (1 - M * M)`). -/
theorem separable_chsh_le_two_of_contraction {m n Λ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype Λ]
    (w : ObservationalFidelity.FinDist Λ) (σA : Λ → DensityState m) (σB : Λ → DensityState n)
    {A₀ A₁ : Matrix m m ℂ} {B₀ B₁ : Matrix n n ℂ}
    (hA₀ : IsHermitian A₀ ∧ IsPosSemidef (1 - A₀ * A₀))
    (hA₁ : IsHermitian A₁ ∧ IsPosSemidef (1 - A₁ * A₁))
    (hB₀ : IsHermitian B₀ ∧ IsPosSemidef (1 - B₀ * B₀))
    (hB₁ : IsHermitian B₁ ∧ IsPosSemidef (1 - B₁ * B₁)) :
    |((∑ l : Λ, (w.w l : ℂ) • ((σA l).mat ⊗ₖ (σB l).mat)) * chshOp A₀ A₁ B₀ B₁).trace.re| ≤ 2 := by
  let a₀ : Λ → ℝ := fun l => ((σA l).mat * A₀).trace.re
  let a₁ : Λ → ℝ := fun l => ((σA l).mat * A₁).trace.re
  let b₀ : Λ → ℝ := fun l => ((σB l).mat * B₀).trace.re
  let b₁ : Λ → ℝ := fun l => ((σB l).mat * B₁).trace.re
  have hexp :
      ((∑ l : Λ, (w.w l : ℂ) • ((σA l).mat ⊗ₖ (σB l).mat)) * chshOp A₀ A₁ B₀ B₁).trace.re =
        ∑ l : Λ, w.w l * (a₀ l * b₀ l + a₀ l * b₁ l + a₁ l * b₀ l - a₁ l * b₁ l) := by
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    congr 1
    simp only [chshOp, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
      Complex.sub_re, Complex.add_re,
      product_state_trace_kronecker_re (σA l) (σB l) hA₀.1 hB₀.1,
      product_state_trace_kronecker_re (σA l) (σB l) hA₀.1 hB₁.1,
      product_state_trace_kronecker_re (σA l) (σB l) hA₁.1 hB₀.1,
      product_state_trace_kronecker_re (σA l) (σB l) hA₁.1 hB₁.1]
    rfl
  rw [hexp]
  exact lhv_chsh_le_two w a₀ a₁ b₀ b₁
    (fun l => abs_trace_mul_hermitian_le_one (σA l) hA₀.1 hA₀.2)
    (fun l => abs_trace_mul_hermitian_le_one (σA l) hA₁.1 hA₁.2)
    (fun l => abs_trace_mul_hermitian_le_one (σB l) hB₀.1 hB₀.2)
    (fun l => abs_trace_mul_hermitian_le_one (σB l) hB₁.1 hB₁.2)

/-- **Separable Quantum CHSH Bound (`separable_chsh_le_two`):**
Any finite convex mixture `w : FinDist Λ` of product states `σA l ⊗ₖ σB l` satisfies `|Tr(ρ_sep * S_CHSH).re| ≤ 2`
for all Hermitian involutions (`IsHermitian M ∧ M * M = 1`). -/
theorem separable_chsh_le_two {m n Λ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype Λ]
    (w : ObservationalFidelity.FinDist Λ) (σA : Λ → DensityState m) (σB : Λ → DensityState n)
    {A₀ A₁ : Matrix m m ℂ} {B₀ B₁ : Matrix n n ℂ}
    (hA₀ : IsHermitian A₀ ∧ A₀ * A₀ = 1)
    (hA₁ : IsHermitian A₁ ∧ A₁ * A₁ = 1)
    (hB₀ : IsHermitian B₀ ∧ B₀ * B₀ = 1)
    (hB₁ : IsHermitian B₁ ∧ B₁ * B₁ = 1) :
    |((∑ l : Λ, (w.w l : ℂ) • ((σA l).mat ⊗ₖ (σB l).mat)) * chshOp A₀ A₁ B₀ B₁).trace.re| ≤ 2 := by
  refine separable_chsh_le_two_of_contraction w σA σB
    ⟨hA₀.1, by rw [hA₀.2, sub_self]; exact isPosSemidef_zero⟩
    ⟨hA₁.1, by rw [hA₁.2, sub_self]; exact isPosSemidef_zero⟩
    ⟨hB₀.1, by rw [hB₀.2, sub_self]; exact isPosSemidef_zero⟩
    ⟨hB₁.1, by rw [hB₁.2, sub_self]; exact isPosSemidef_zero⟩

/-- Finite-mixture separability predicate on bipartite density states. -/
def IsSeparable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (ρ : DensityState (m × n)) : Prop :=
  ∃ (Λ : Type) (_ : Fintype Λ) (w : ObservationalFidelity.FinDist Λ)
    (σA : Λ → DensityState m) (σB : Λ → DensityState n),
    ρ.mat = ∑ l : Λ, (w.w l : ℂ) • ((σA l).mat ⊗ₖ (σB l).mat)

theorem isSeparable_chsh_le_two {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ρ : DensityState (m × n)} (hsep : IsSeparable ρ)
    {A₀ A₁ : Matrix m m ℂ} {B₀ B₁ : Matrix n n ℂ}
    (hA₀ : IsHermitian A₀ ∧ A₀ * A₀ = 1)
    (hA₁ : IsHermitian A₁ ∧ A₁ * A₁ = 1)
    (hB₀ : IsHermitian B₀ ∧ B₀ * B₀ = 1)
    (hB₁ : IsHermitian B₁ ∧ B₁ * B₁ = 1) :
    |(ρ.mat * chshOp A₀ A₁ B₀ B₁).trace.re| ≤ 2 := by
  rcases hsep with ⟨Λ, _, w, σA, σB, hmat⟩
  rw [hmat]
  exact separable_chsh_le_two w σA σB hA₀ hA₁ hB₀ hB₁

/-- Standard CHSH observable `A₀ = Z`. -/
def chshA₀ : Matrix (Fin 2) (Fin 2) ℂ := bellPauliZ

/-- Standard CHSH observable `A₁ = X`. -/
def chshA₁ : Matrix (Fin 2) (Fin 2) ℂ := bellPauliX

/-- Standard CHSH observable `B₀ = (Z + X) / √2`. -/
noncomputable def chshB₀ : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (bellPauliZ + bellPauliX)

/-- Standard CHSH observable `B₁ = (Z - X) / √2`. -/
noncomputable def chshB₁ : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (bellPauliZ - bellPauliX)

/-- CHSH operator `S_CHSH` of the standard observables on `Fin 2 × Fin 2`. -/
noncomputable def bellChshOp : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  chshOp chshA₀ chshA₁ chshB₀ chshB₁

theorem chshA₀_involution : IsHermitian chshA₀ ∧ chshA₀ * chshA₀ = 1 :=
  ⟨bellPauliZ_isHermitian, bellPauliZ_sq⟩

theorem chshA₁_involution : IsHermitian chshA₁ ∧ chshA₁ * chshA₁ = 1 :=
  ⟨bellPauliX_isHermitian, bellPauliX_sq⟩

theorem chshB₀_involution : IsHermitian chshB₀ ∧ chshB₀ * chshB₀ = 1 := by
  refine ⟨(bellPauliZ_isHermitian.add bellPauliX_isHermitian).smul_real _, ?_⟩
  simp only [chshB₀, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have hs : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    rw [hs]
    norm_num
  have hmat : (bellPauliZ + bellPauliX) * (bellPauliZ + bellPauliX) = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    calc
      (bellPauliZ + bellPauliX) * (bellPauliZ + bellPauliX)
          = bellPauliZ * bellPauliZ + (bellPauliZ * bellPauliX + bellPauliX * bellPauliZ) +
              bellPauliX * bellPauliX := by
        simp only [Matrix.add_mul, Matrix.mul_add]
        abel
      _ = 1 + 0 + 1 := by
        rw [bellPauliZ_sq, bellPauliZ_mul_X_add_X_mul_Z, bellPauliX_sq]
      _ = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [add_zero, two_smul]
  rw [hsq, hmat, smul_smul]
  norm_num

theorem chshB₁_involution : IsHermitian chshB₁ ∧ chshB₁ * chshB₁ = 1 := by
  refine ⟨(bellPauliZ_isHermitian.sub bellPauliX_isHermitian).smul_real _, ?_⟩
  simp only [chshB₁, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have hs : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    rw [hs]
    norm_num
  have hmat : (bellPauliZ - bellPauliX) * (bellPauliZ - bellPauliX) = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    calc
      (bellPauliZ - bellPauliX) * (bellPauliZ - bellPauliX)
          = bellPauliZ * bellPauliZ - (bellPauliZ * bellPauliX + bellPauliX * bellPauliZ) +
              bellPauliX * bellPauliX := by
        simp only [Matrix.sub_mul, Matrix.mul_sub]
        abel
      _ = 1 - 0 + 1 := by
        rw [bellPauliZ_sq, bellPauliZ_mul_X_add_X_mul_Z, bellPauliX_sq]
      _ = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [sub_zero, two_smul]
  rw [hsq, hmat, smul_smul]
  norm_num

theorem bellPhiPlus_trace_ZZ :
    (bellPhiPlus.mat * (bellPauliZ ⊗ₖ bellPauliZ)).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker_apply,
    bellPhiPlus, bellPhiPlusMat, Matrix.of_apply, bellPauliZ, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

theorem bellPhiPlus_trace_ZX :
    (bellPhiPlus.mat * (bellPauliZ ⊗ₖ bellPauliX)).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker_apply,
    bellPhiPlus, bellPhiPlusMat, Matrix.of_apply, bellPauliZ, bellPauliX,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

theorem bellPhiPlus_trace_XZ :
    (bellPhiPlus.mat * (bellPauliX ⊗ₖ bellPauliZ)).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker_apply,
    bellPhiPlus, bellPhiPlusMat, Matrix.of_apply, bellPauliX, bellPauliZ,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

theorem bellPhiPlus_trace_XX :
    (bellPhiPlus.mat * (bellPauliX ⊗ₖ bellPauliX)).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker_apply,
    bellPhiPlus, bellPhiPlusMat, Matrix.of_apply, bellPauliX, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

/-- **CHSH value `2 * √2` at one Bell state (`bell_chsh_eq_two_sqrt_two`):**
`bellPhiPlus` gives `Tr(ρ₊ * S_CHSH).re = 2 * √2 > 2` for the standard observables `A₀, A₁, B₀, B₁`
(verified involutions). Beside `lhv_chsh_le_two` and `separable_chsh_le_two` (both `≤ 2`); the
quantum upper bound `2 * √2` over all states and observables is not proved. -/
theorem bell_chsh_eq_two_sqrt_two :
    (bellPhiPlus.mat * bellChshOp).trace.re = 2 * Real.sqrt 2 ∧
    (2 : ℝ) < (bellPhiPlus.mat * bellChshOp).trace.re := by
  have h1 : (bellPhiPlus.mat * (chshA₀ ⊗ₖ chshB₀)).trace = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [chshA₀, chshB₀, kronecker_smul_right_mat, kronecker_add_right_mat, Matrix.mul_smul,
      Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, bellPhiPlus_trace_ZZ,
      bellPhiPlus_trace_ZX, add_zero, smul_eq_mul, mul_one]
  have h2 : (bellPhiPlus.mat * (chshA₀ ⊗ₖ chshB₁)).trace = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [chshA₀, chshB₁, kronecker_smul_right_mat, kronecker_sub_right_mat, Matrix.mul_smul,
      Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub, bellPhiPlus_trace_ZZ,
      bellPhiPlus_trace_ZX, sub_zero, smul_eq_mul, mul_one]
  have h3 : (bellPhiPlus.mat * (chshA₁ ⊗ₖ chshB₀)).trace = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [chshA₁, chshB₀, kronecker_smul_right_mat, kronecker_add_right_mat, Matrix.mul_smul,
      Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, bellPhiPlus_trace_XZ,
      bellPhiPlus_trace_XX, zero_add, smul_eq_mul, mul_one]
  have h4 : (bellPhiPlus.mat * (chshA₁ ⊗ₖ chshB₁)).trace = -((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [chshA₁, chshB₁, kronecker_smul_right_mat, kronecker_sub_right_mat, Matrix.mul_smul,
      Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub, bellPhiPlus_trace_XZ,
      bellPhiPlus_trace_XX, zero_sub, smul_eq_mul, mul_neg, mul_one]
  have hval : (bellPhiPlus.mat * bellChshOp).trace.re = 2 * Real.sqrt 2 := by
    simp only [bellChshOp, chshOp, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
      h1, h2, h3, h4, Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re]
    have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [ne_of_gt hs_pos]
    linarith
  have hgt : (2 : ℝ) < 2 * Real.sqrt 2 := by
    have hs1 : (1 : ℝ) < Real.sqrt 2 := by
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  exact ⟨hval, hval ▸ hgt⟩

/-- **Non-Separability of `bellPhiPlus` (`bell_not_separable`):**
`bellPhiPlus` cannot be written as any finite convex mixture of product density states. -/
theorem bell_not_separable : ¬ IsSeparable bellPhiPlus := by
  intro hsep
  have hle := isSeparable_chsh_le_two hsep
    chshA₀_involution chshA₁_involution chshB₀_involution chshB₁_involution
  have hgt := bell_chsh_eq_two_sqrt_two.2
  have hle' : (bellPhiPlus.mat * bellChshOp).trace.re ≤ 2 := (abs_le.mp hle).2
  linarith

theorem bellPhiMinus_trace_ZZ :
    (bellPhiMinus.mat * (bellPauliZ ⊗ₖ bellPauliZ)).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker_apply,
    bellPhiMinus, bellPhiMinusMat, Matrix.of_apply, bellPauliZ, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

theorem bellPhiMinus_trace_ZX :
    (bellPhiMinus.mat * (bellPauliZ ⊗ₖ bellPauliX)).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker_apply,
    bellPhiMinus, bellPhiMinusMat, Matrix.of_apply, bellPauliZ, bellPauliX,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

theorem bellPhiMinus_trace_XZ :
    (bellPhiMinus.mat * (bellPauliX ⊗ₖ bellPauliZ)).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker_apply,
    bellPhiMinus, bellPhiMinusMat, Matrix.of_apply, bellPauliX, bellPauliZ,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

theorem bellPhiMinus_trace_XX :
    (bellPhiMinus.mat * (bellPauliX ⊗ₖ bellPauliX)).trace = -1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker_apply,
    bellPhiMinus, bellPhiMinusMat, Matrix.of_apply, bellPauliX, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

/-- Non-separability of `bellPhiMinus` via `(A₀, A₁, B₀, B₁) = (Z, X, B₁, B₀)`. -/
theorem bellPhiMinus_not_separable : ¬ IsSeparable bellPhiMinus := by
  intro hsep
  have hle := isSeparable_chsh_le_two hsep
    chshA₀_involution chshA₁_involution chshB₁_involution chshB₀_involution
  have h1 : (bellPhiMinus.mat * (chshA₀ ⊗ₖ chshB₁)).trace = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [chshA₀, chshB₁, kronecker_smul_right_mat, kronecker_sub_right_mat, Matrix.mul_smul,
      Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub, bellPhiMinus_trace_ZZ,
      bellPhiMinus_trace_ZX, sub_zero, smul_eq_mul, mul_one]
  have h2 : (bellPhiMinus.mat * (chshA₀ ⊗ₖ chshB₀)).trace = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [chshA₀, chshB₀, kronecker_smul_right_mat, kronecker_add_right_mat, Matrix.mul_smul,
      Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, bellPhiMinus_trace_ZZ,
      bellPhiMinus_trace_ZX, add_zero, smul_eq_mul, mul_one]
  have h3 : (bellPhiMinus.mat * (chshA₁ ⊗ₖ chshB₁)).trace = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [chshA₁, chshB₁, kronecker_smul_right_mat, kronecker_sub_right_mat, Matrix.mul_smul,
      Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub, bellPhiMinus_trace_XZ,
      bellPhiMinus_trace_XX, smul_eq_mul]
    ring
  have h4 : (bellPhiMinus.mat * (chshA₁ ⊗ₖ chshB₀)).trace = -((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [chshA₁, chshB₀, kronecker_smul_right_mat, kronecker_add_right_mat, Matrix.mul_smul,
      Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, bellPhiMinus_trace_XZ,
      bellPhiMinus_trace_XX, zero_add, smul_eq_mul, mul_neg, mul_one]
  have hval : (bellPhiMinus.mat * chshOp chshA₀ chshA₁ chshB₁ chshB₀).trace.re = 2 * Real.sqrt 2 := by
    simp only [chshOp, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
      h1, h2, h3, h4, Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re]
    have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [ne_of_gt hs_pos]
    linarith
  have hs1 : (1 : ℝ) < Real.sqrt 2 := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hle' : (bellPhiMinus.mat * chshOp chshA₀ chshA₁ chshB₁ chshB₀).trace.re ≤ 2 := (abs_le.mp hle).2
  linarith

/-! ## Section 4: Proposition 3C — Universal Three-Layer Blindness Separation -/

/-- **Proposition 3C (`three_layer_blindness_separation`):**
Unifies all three formal layers on one structural theorem:
1. **Layer 1 (`Becoming.OplaxHistory.C2CoupledAlignmentWitness`):** deterministic projection
   `c2ProjMicro` agrees (`= 1`) while viability splits (`c2_coupled_fiber_split`).
2. **Layer 2 (`ObservationalFidelity`):** classical `tvDist = 0` under `c2FinProj` coexists with
   `FiberViabilitySplit` (`zero_tv_does_not_prevent_fiber_viability_split`), `joint_marginal_not_implies_joint_dist`
   exhibits `diagLift fairBool` matching `fairBool` marginals, and universal classical data processing
   (`tvDist_pushforward_le`) coexists with the commutative-only LHV polytope bound `lhv_chsh_le_two`.
3. **Layer 3 (`BellBlindness`):** `bellPhiPlus` and `bellPhiMinus` have `traceDist = 0` on both local
   subsystems and identical `Z ⊗ Z` classical joint distribution `diagLift fairBool`, yet are globally
   orthogonal (`traceDist = 1`), obey universal quantum data processing (`traceDist_data_processing`),
   and violate the commutative/separable CHSH `≤ 2` law (`2 < 2 * √2`, `¬ IsSeparable bellPhiPlus`). -/
theorem three_layer_blindness_separation :
    -- Layer 1: Deterministic relational fiber split
    Becoming.OplaxHistory.FiberViabilitySplit
      Becoming.OplaxHistory.C2CoupledAlignmentWitness.c2ProjMicro
      (Becoming.Viability.Kernel Becoming.OplaxHistory.C2CoupledAlignmentWitness.proc
        Becoming.OplaxHistory.C2CoupledAlignmentWitness.guardS) ∧
    -- Layer 2: Classical zero-TV fiber split + marginal-vs-joint gap + TV data processing
    (ObservationalFidelity.tvDist
        (ObservationalFidelity.pushforward ObservationalFidelity.c2FinProj
          (ObservationalFidelity.diracDist ObservationalFidelity.c2FinInPhase))
        (ObservationalFidelity.pushforward ObservationalFidelity.c2FinProj
          (ObservationalFidelity.diracDist ObservationalFidelity.c2FinAntiPhase)) = 0 ∧
      Becoming.OplaxHistory.FiberViabilitySplit
        ObservationalFidelity.c2FinProj ObservationalFidelity.c2FinViable ∧
      (∀ ν : ObservationalFidelity.FinDist (Bool × Bool),
        ObservationalFidelity.diagSupport ν →
        (1 / 2 : ℝ) ≤ ObservationalFidelity.tvDist ν ObservationalFidelity.uniformPairBool) ∧
      (∀ (Y Z : Type) [Fintype Y] [Fintype Z] (g : Y → Z)
          (μ ν : ObservationalFidelity.FinDist Y),
        ObservationalFidelity.tvDist (ObservationalFidelity.pushforward g μ)
          (ObservationalFidelity.pushforward g ν) ≤ ObservationalFidelity.tvDist μ ν)) ∧
    -- Commutative-only laws: classical LHV CHSH ≤ 2 & separable quantum CHSH ≤ 2
    ((∀ (Λ : Type) [Fintype Λ] (p : ObservationalFidelity.FinDist Λ) (a₀ a₁ b₀ b₁ : Λ → ℝ),
        (∀ l, |a₀ l| ≤ 1) → (∀ l, |a₁ l| ≤ 1) → (∀ l, |b₀ l| ≤ 1) → (∀ l, |b₁ l| ≤ 1) →
        |∑ l : Λ, p.w l * (a₀ l * b₀ l + a₀ l * b₁ l + a₁ l * b₀ l - a₁ l * b₁ l)| ≤ 2) ∧
      (∀ (Λ : Type) [Fintype Λ] (w : ObservationalFidelity.FinDist Λ)
          (σA : Λ → DensityState (Fin 2)) (σB : Λ → DensityState (Fin 2))
          (A₀ A₁ B₀ B₁ : Matrix (Fin 2) (Fin 2) ℂ),
        (IsHermitian A₀ ∧ A₀ * A₀ = 1) → (IsHermitian A₁ ∧ A₁ * A₁ = 1) →
        (IsHermitian B₀ ∧ B₀ * B₀ = 1) → (IsHermitian B₁ ∧ B₁ * B₁ = 1) →
        |((∑ l : Λ, (w.w l : ℂ) • ((σA l).mat ⊗ₖ (σB l).mat)) * chshOp A₀ A₁ B₀ B₁).trace.re| ≤ 2)) ∧
    -- Layer 3: Bell local/classical-joint blindness vs global orthogonality, quantum DPI, & CHSH > 2
    (traceDist (partialTraceA_density bellPhiPlus) (partialTraceA_density bellPhiMinus) = 0 ∧
      traceDist (partialTraceB_density bellPhiPlus) (partialTraceB_density bellPhiMinus) = 0 ∧
      compBasisJointDist bellPhiPlus = ObservationalFidelity.diagLift ObservationalFidelity.fairBool ∧
      compBasisJointDist bellPhiMinus = ObservationalFidelity.diagLift ObservationalFidelity.fairBool ∧
      (bellPhiPlus.mat * bellPhiMinus.mat).trace = 0 ∧
      traceDist bellPhiPlus bellPhiMinus = 1 ∧
      (∀ (ι m n : Type) [Fintype ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
          (Φ : KrausChannel ι m n) (ρ σ : DensityState m),
        traceDist (Φ.applyDensity ρ) (Φ.applyDensity σ) ≤ traceDist ρ σ) ∧
      (bellPhiPlus.mat * bellChshOp).trace.re = 2 * Real.sqrt 2 ∧
      (2 : ℝ) < (bellPhiPlus.mat * bellChshOp).trace.re ∧
      ¬ IsSeparable bellPhiPlus) := by
  have hL2 := ObservationalFidelity.zero_tv_does_not_prevent_fiber_viability_split
  have hL3 := bell_local_marginals_blind_and_global_orthogonal
  have hChsh := bell_chsh_eq_two_sqrt_two
  refine ⟨Becoming.OplaxHistory.C2CoupledAlignmentWitness.c2_coupled_fiber_split,
    ⟨hL2.2.1, hL2.2.2.2.1, ObservationalFidelity.joint_marginal_not_implies_joint_dist.2,
      fun _ _ _ _ g μ ν => ObservationalFidelity.tvDist_pushforward_le g μ ν⟩,
    ⟨fun _ _ p a₀ a₁ b₀ b₁ ha₀ ha₁ hb₀ hb₁ => lhv_chsh_le_two p a₀ a₁ b₀ b₁ ha₀ ha₁ hb₀ hb₁,
      fun _ _ w σA σB A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁ =>
        separable_chsh_le_two w σA σB hA₀ hA₁ hB₀ hB₁⟩,
    ⟨hL3.2.2.2.2.1, hL3.2.2.2.2.2.1, hL3.2.2.2.2.2.2.2.2.1, hL3.2.2.2.2.2.2.2.2.2.1,
      hL3.2.2.2.2.2.2.2.2.2.2.1, hL3.2.2.2.2.2.2.2.2.2.2.2.2,
      fun _ _ _ _ _ _ _ _ Φ ρ σ => traceDist_data_processing Φ ρ σ,
      hChsh.1, hChsh.2, bell_not_separable⟩⟩

end QuantumOperatorLayer
