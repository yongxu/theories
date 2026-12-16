import QuantumOperatorLayer.QuantumOperatorBase
import Mathlib.Tactic

/-!
# Canonical Bipartite Partial Traces & Product Marginals (`QuantumOperatorLayer.PartialTrace`)

Consolidated partial-trace definitions, CPTP Kraus realizations, and Kronecker product marginals
unified from `BellBlindness` (`partialTraceA`, `partialTraceB`, `partialTraceA_density`,
`partialTraceB_density`) and `PureMarginalFactorization` (`partialTraceLeft`, `partialTraceRight`,
`partialTraceLeftChannel`, `partialTraceRightChannel`, `prodDensity`).
-/

namespace QuantumOperatorLayer

open scoped Matrix Kronecker BigOperators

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


/-- Partial trace over the right subsystem `n`: `(Tr₂ M)_{i, i'} = ∑ j, M (i, j) (i', j)` (alias for `partialTraceB`). -/
noncomputable abbrev partialTraceRight {m n : Type*} [Fintype n]
    (M : Matrix (m × n) (m × n) ℂ) : Matrix m m ℂ :=
  partialTraceB M

/-- Partial trace over the left subsystem `m`: `(Tr₁ M)_{j, j'} = ∑ i, M (i, j) (i, j')` (alias for `partialTraceA`). -/
noncomputable abbrev partialTraceLeft {m n : Type*} [Fintype m]
    (M : Matrix (m × n) (m × n) ℂ) : Matrix n n ℂ :=
  partialTraceA M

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
  simp [partialTraceRight, partialTraceB]

theorem partialTraceLeft_zero {m n : Type*} [Fintype m] :
    partialTraceLeft (0 : Matrix (m × n) (m × n) ℂ) = 0 := by
  ext j j'
  simp [partialTraceLeft, partialTraceA]

theorem partialTraceRight_add {m n : Type*} [Fintype n]
    (M N : Matrix (m × n) (m × n) ℂ) :
    partialTraceRight (M + N) = partialTraceRight M + partialTraceRight N := by
  ext i i'
  simp [partialTraceRight, partialTraceB, Finset.sum_add_distrib]

theorem partialTraceLeft_add {m n : Type*} [Fintype m]
    (M N : Matrix (m × n) (m × n) ℂ) :
    partialTraceLeft (M + N) = partialTraceLeft M + partialTraceLeft N := by
  ext j j'
  simp [partialTraceLeft, partialTraceA, Finset.sum_add_distrib]

theorem partialTraceRight_sub {m n : Type*} [Fintype n]
    (M N : Matrix (m × n) (m × n) ℂ) :
    partialTraceRight (M - N) = partialTraceRight M - partialTraceRight N := by
  ext i i'
  simp [partialTraceRight, partialTraceB, Finset.sum_sub_distrib]

theorem partialTraceLeft_sub {m n : Type*} [Fintype m]
    (M N : Matrix (m × n) (m × n) ℂ) :
    partialTraceLeft (M - N) = partialTraceLeft M - partialTraceLeft N := by
  ext j j'
  simp [partialTraceLeft, partialTraceA, Finset.sum_sub_distrib]

theorem partialTraceRight_smul {m n : Type*} [Fintype n]
    (c : ℂ) (M : Matrix (m × n) (m × n) ℂ) :
    partialTraceRight (c • M) = c • partialTraceRight M := by
  ext i i'
  simp [partialTraceRight, partialTraceB, Finset.mul_sum]

theorem partialTraceLeft_smul {m n : Type*} [Fintype m]
    (c : ℂ) (M : Matrix (m × n) (m × n) ℂ) :
    partialTraceLeft (c • M) = c • partialTraceLeft M := by
  ext j j'
  simp [partialTraceLeft, partialTraceA, Finset.mul_sum]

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
  simp only [KrausChannel.apply, partialTraceRightChannel, partialTraceRight, partialTraceB, Matrix.sum_apply,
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
  simp only [KrausChannel.apply, partialTraceLeftChannel, partialTraceLeft, partialTraceA, Matrix.sum_apply,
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
  simp only [partialTraceRight, partialTraceB, Matrix.of_apply, Matrix.kronecker_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag_apply]
  rw [← Finset.mul_sum, mul_comm]

theorem partialTraceLeft_kronecker {m n : Type*} [Fintype m]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    partialTraceLeft (A ⊗ₖ B) = A.trace • B := by
  ext j j'
  simp only [partialTraceLeft, partialTraceA, Matrix.of_apply, Matrix.kronecker_apply, Matrix.smul_apply,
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


end QuantumOperatorLayer
