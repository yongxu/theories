import QuantumOperatorLayer
import OperationalSpace.Base
import OperationalSpace.Classicality
import QuantumOperatorLayer.QuantumL3
import CausalSpaceProjection.ComplexNecessity
import QuantumOnticFoundations.BornRuleUniqueness
import Mathlib.Tactic

/-!
# High-Dimensional Quantum Reconstruction & Local-Tomography Selection (`QuantumDeepFoundations.HighDimQuantumReconstruction`)

Pillar 2 of `QuantumDeepFoundations` (`CFP7`). Formalizes:

1. **Algebraic Jordan/GPT Tomographic Dimension Law & Arbitrary-Dimension Selection (`tomoDim`,
   `two_mul_tomoDim`, `local_tomography_selects_complex`):**
   Defines `tomoDim r d := d + r * d * (d - 1) / 2` covering real (`r = 1`), complex (`r = 2`),
   and quaternionic (`r = 4`) Jordan matrix dimensions (joined directly to `realSymDim`,
   `complexHermDim`, `quatHermDim`), proves `2 * tomoDim r d = 2 * d + r * d * (d - 1)`, and
   proves that for all `d₁, d₂ ≥ 2` and `r ≥ 1`, local tomography `tomoDim r (d₁ * d₂) =
   tomoDim r d₁ * tomoDim r d₂` holds **if and only if `r = 2`** (complex quantum mechanics),
   with explicit `0`-axiom two-qubit evaluations (`10 ≠ 9`, `16 = 16`, `28 ≠ 36`).
2. **General `d`-Level Composite Density Purity & Busch Born Uniqueness (`densityPurity`,
   `densityPurity_le_one`, `one_div_dim_le_densityPurity`, `densityPurity_kronecker`,
   `highDim_busch_born_rule_exists_unique`, `highDim_composite_local_effect_tomography_unique`):**
   Joins `QuantumOnticFoundations.BornRuleUniqueness` (`psd_le_trace_smul_one`,
   `busch_born_rule_exists_unique`, `busch_operational_effect_born_rule`),
   `OperationalSpace.Models.QuantumL3`, and `CausalSpaceProjection.complex_local_tomography_holds_effects`
   to prove `1 / d ≤ Tr(ρ²) ≤ 1` for every `DensityState (Fin d)`, `Tr((ρ_A ⊗ₖ ρ_B)²) =
   Tr(ρ_A²) * Tr(ρ_B²)`, and arbitrary-dimension Born-state uniqueness from local product effects.
3. **Explicit Boundary Walls:**
   - **Real-Quantum Local-Tomography Wall (`real_single_system_psd_trace_preserved`,
     `real_composite_local_tomography_wall`, `real_two_qubit_y_tensor_y_blind_witness`):**
     Real quantum theory (`r = 1`) preserves single-system PSD and `trace = 1` yet fails composite
     local tomography (`K_1(d₁ d₂) > K_1(d₁) K_1(d₂)`), leaving `realBlindStatePlus ≠
     realBlindStateMinus` indistinguishable on all local symmetric products while separated by `Y ⊗ Y`.
   - **Dimension-2 Non-Born Projector Wall vs. Busch POVM Sufficiency (`nonBornProjectiveVal_not_effectMeasure`,
     `dim_two_nonborn_wall_vs_busch_highdim`):** At `d = 2`, orthogonal-projector additivity admits
     the `{0, 1}` non-Born valuation `nonBornProjectiveValuation` (which extends to no
     `EffectProbabilityMeasure (Fin 2)`), whereas POVM effect additivity yields a unique Born
     `DensityState (Fin d)` for every `d ≥ 1` (and in particular `d ≥ 3`).
-/

namespace QuantumDeepFoundations

open scoped Matrix Kronecker BigOperators
open QuantumOperatorLayer OperationalSpace OperationalSpace.Models.QuantumL3
open CausalSpaceProjection QuantumOnticFoundations

/-! ## Section 1: Tomographic Dimension Law & Local-Tomography Selection -/

/-- Algebraic Jordan/GPT tomographic parameter count `K_r(d) = d + r * d * (d - 1) / 2`
for division-algebra rank `r` (`r = 1` real, `r = 2` complex, `r = 4` quaternionic) and
system Hilbert-space dimension `d`. -/
def tomoDim (r d : ℕ) : ℕ :=
  d + r * d * (d - 1) / 2

theorem two_dvd_mul_pred (d : ℕ) : 2 ∣ d * (d - 1) := by
  cases d with
  | zero => exact ⟨0, rfl⟩
  | succ k =>
    rw [Nat.succ_sub_one, mul_comm]
    exact Nat.two_dvd_mul_add_one k

/-- Division-free doubling law `2 * tomoDim r d = 2 * d + r * d * (d - 1)`. -/
theorem two_mul_tomoDim (r d : ℕ) : 2 * tomoDim r d = 2 * d + r * d * (d - 1) := by
  unfold tomoDim
  have hdvd : 2 ∣ r * d * (d - 1) := by
    obtain ⟨m, hm⟩ := two_dvd_mul_pred d
    refine ⟨r * m, ?_⟩
    rw [mul_assoc, hm]
    ring
  rw [mul_add, mul_comm 2 (r * d * (d - 1) / 2), Nat.div_mul_cancel hdvd]

/-- `tomoDim 1 d` coincides with `realSymDim d = d * (d + 1) / 2`. -/
theorem tomoDim_one_eq_realSymDim (d : ℕ) : tomoDim 1 d = realSymDim d := by
  apply Nat.mul_left_cancel (by decide : 0 < 2)
  rw [two_mul_tomoDim, realSymDim]
  rw [mul_comm 2 (d * (d + 1) / 2), Nat.div_mul_cancel (Nat.two_dvd_mul_add_one d)]
  cases d with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one]
    ring

/-- `tomoDim 2 d` coincides with `complexHermDim d = d * d`. -/
theorem tomoDim_two_eq_complexHermDim (d : ℕ) : tomoDim 2 d = complexHermDim d := by
  apply Nat.mul_left_cancel (by decide : 0 < 2)
  rw [two_mul_tomoDim, complexHermDim]
  cases d with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one]
    ring

/-- `tomoDim 4 d` coincides with `quatHermDim d = d * (2 * d - 1)`. -/
theorem tomoDim_four_eq_quatHermDim (d : ℕ) : tomoDim 4 d = quatHermDim d := by
  apply Nat.mul_left_cancel (by decide : 0 < 2)
  rw [two_mul_tomoDim, quatHermDim]
  cases d with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    ring

/-- Exact division-free gap identity for `r ≤ 2`:
`4 * tomoDim r (d₁ * d₂) = 4 * (tomoDim r d₁ * tomoDim r d₂) + d₁ * d₂ * (d₁ - 1) * (d₂ - 1) * r * (2 - r)`. -/
theorem four_mul_tomoDim_gap_le_two (r d₁ d₂ : ℕ) (hr : r ≤ 2) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    4 * tomoDim r (d₁ * d₂) =
      4 * (tomoDim r d₁ * tomoDim r d₂) + d₁ * d₂ * (d₁ - 1) * (d₂ - 1) * r * (2 - r) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hd₁
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hd₂
  have h4L : 4 * tomoDim r ((1 + a) * (1 + b)) =
      2 * (2 * tomoDim r ((1 + a) * (1 + b))) := by ring
  have h4R : 4 * (tomoDim r (1 + a) * tomoDim r (1 + b)) =
      (2 * tomoDim r (1 + a)) * (2 * tomoDim r (1 + b)) := by ring
  rw [h4L, h4R, two_mul_tomoDim, two_mul_tomoDim, two_mul_tomoDim]
  have hsub1 : 1 + a - 1 = a := by omega
  have hsub2 : 1 + b - 1 = b := by omega
  have hsub12 : (1 + a) * (1 + b) - 1 = a + b + a * b := by
    have hmul : (1 + a) * (1 + b) = (a + b + a * b) + 1 := by ring
    omega
  rw [hsub1, hsub2, hsub12]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> ring

/-- Exact division-free gap identity for `2 ≤ r`:
`4 * (tomoDim r d₁ * tomoDim r d₂) = 4 * tomoDim r (d₁ * d₂) + d₁ * d₂ * (d₁ - 1) * (d₂ - 1) * r * (r - 2)`. -/
theorem four_mul_tomoDim_gap_ge_two (r d₁ d₂ : ℕ) (hr : 2 ≤ r) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    4 * (tomoDim r d₁ * tomoDim r d₂) =
      4 * tomoDim r (d₁ * d₂) + d₁ * d₂ * (d₁ - 1) * (d₂ - 1) * r * (r - 2) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hd₁
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hd₂
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  have h4L : 4 * tomoDim (2 + k) ((1 + a) * (1 + b)) =
      2 * (2 * tomoDim (2 + k) ((1 + a) * (1 + b))) := by ring
  have h4R : 4 * (tomoDim (2 + k) (1 + a) * tomoDim (2 + k) (1 + b)) =
      (2 * tomoDim (2 + k) (1 + a)) * (2 * tomoDim (2 + k) (1 + b)) := by ring
  rw [h4L, h4R, two_mul_tomoDim, two_mul_tomoDim, two_mul_tomoDim]
  have hsub1 : 1 + a - 1 = a := by omega
  have hsub2 : 1 + b - 1 = b := by omega
  have hsub12 : (1 + a) * (1 + b) - 1 = a + b + a * b := by
    have hmul : (1 + a) * (1 + b) = (a + b + a * b) + 1 := by ring
    omega
  have hsubr : 2 + k - 2 = k := by omega
  rw [hsub1, hsub2, hsub12, hsubr]
  ring

/-- For real quantum mechanics (`r = 1`), composite tomographic dimension strictly exceeds the
product of local tomographic dimensions for all `d₁, d₂ ≥ 2`. -/
theorem tomoDim_real_strict_excess (d₁ d₂ : ℕ) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) :
    tomoDim 1 d₁ * tomoDim 1 d₂ < tomoDim 1 (d₁ * d₂) := by
  have hgap := four_mul_tomoDim_gap_le_two 1 d₁ d₂ (by omega) (by omega) (by omega)
  have hpos : 0 < d₁ * d₂ * (d₁ - 1) * (d₂ - 1) * 1 * (2 - 1) := by
    have h1 : 0 < d₁ := by omega
    have h2 : 0 < d₂ := by omega
    have h3 : 0 < d₁ - 1 := by omega
    have h4 : 0 < d₂ - 1 := by omega
    positivity
  omega

/-- For complex quantum mechanics (`r = 2`), local tomography holds identically across all dimensions. -/
theorem tomoDim_complex_exact_product (d₁ d₂ : ℕ) :
    tomoDim 2 (d₁ * d₂) = tomoDim 2 d₁ * tomoDim 2 d₂ := by
  rw [tomoDim_two_eq_complexHermDim, tomoDim_two_eq_complexHermDim,
    tomoDim_two_eq_complexHermDim]
  unfold complexHermDim
  ring

/-- For every `r ≥ 3` (including quaternionic `r = 4`), composite tomographic dimension falls
strictly below the product of local tomographic dimensions for all `d₁, d₂ ≥ 2`. -/
theorem tomoDim_super_complex_strict_deficit (r d₁ d₂ : ℕ) (hr : 3 ≤ r)
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) :
    tomoDim r (d₁ * d₂) < tomoDim r d₁ * tomoDim r d₂ := by
  have hgap := four_mul_tomoDim_gap_ge_two r d₁ d₂ (by omega) (by omega) (by omega)
  have hpos : 0 < d₁ * d₂ * (d₁ - 1) * (d₂ - 1) * r * (r - 2) := by
    have h1 : 0 < d₁ := by omega
    have h2 : 0 < d₂ := by omega
    have h3 : 0 < d₁ - 1 := by omega
    have h4 : 0 < d₂ - 1 := by omega
    have h5 : 0 < r := by omega
    have h6 : 0 < r - 2 := by omega
    positivity
  omega

/-- **Arbitrary-Dimension Local-Tomography Selection Theorem (`local_tomography_selects_complex`):**
For all subsystem dimensions `d₁, d₂ ≥ 2` and Jordan rank `r ≥ 1`, composite tomographic
dimension factorizes as `tomoDim r (d₁ * d₂) = tomoDim r d₁ * tomoDim r d₂` **if and only if**
`r = 2` (complex quantum mechanics). -/
theorem local_tomography_selects_complex (r d₁ d₂ : ℕ) (hr : 1 ≤ r)
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) :
    tomoDim r (d₁ * d₂) = tomoDim r d₁ * tomoDim r d₂ ↔ r = 2 := by
  constructor
  · intro heq
    rcases (by omega : r = 1 ∨ r = 2 ∨ 3 ≤ r) with rfl | rfl | hr3
    · exact absurd heq (ne_of_gt (tomoDim_real_strict_excess d₁ d₂ hd₁ hd₂))
    · rfl
    · exact absurd heq (ne_of_lt (tomoDim_super_complex_strict_deficit r d₁ d₂ hr3 hd₁ hd₂))
  · rintro rfl
    exact tomoDim_complex_exact_product d₁ d₂

/-- Concrete two-qubit real refutation (`0` axioms): `K_1(4) = 10 ≠ 9 = K_1(2) * K_1(2)`. -/
theorem tomoDim_real_two_qubit :
    tomoDim 1 (2 * 2) = 10 ∧
    tomoDim 1 2 * tomoDim 1 2 = 9 ∧
    tomoDim 1 (2 * 2) ≠ tomoDim 1 2 * tomoDim 1 2 :=
  ⟨rfl, rfl, fun h => Nat.ne_of_gt (Nat.lt_succ_self 9) h⟩

/-- Concrete two-qubit complex witness (`0` axioms): `K_2(4) = 16 = K_2(2) * K_2(2)`. -/
theorem tomoDim_complex_two_qubit :
    tomoDim 2 (2 * 2) = 16 ∧
    tomoDim 2 2 * tomoDim 2 2 = 16 :=
  ⟨rfl, rfl⟩

/-- Concrete two-qubit quaternionic refutation (`0` axioms): `K_4(4) = 28 ≠ 36 = K_4(2) * K_4(2)`. -/
theorem tomoDim_quat_two_qubit :
    tomoDim 4 (2 * 2) = 28 ∧
    tomoDim 4 2 * tomoDim 4 2 = 36 ∧
    tomoDim 4 (2 * 2) ≠ tomoDim 4 2 * tomoDim 4 2 :=
  ⟨rfl, rfl, fun h => Nat.ne_of_lt (Nat.lt_add_of_pos_right (n := 28) (k := 8) (Nat.zero_lt_succ 7)) h⟩

/-! ## Section 2: General `d`-Level Density Purity, Kronecker Multiplicativity & Born Uniqueness -/

/-- State purity `Tr(ρ²)` for any finite-dimensional quantum `DensityState n`. -/
noncomputable def densityPurity {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) : ℝ :=
  (ρ.mat * ρ.mat).trace.re

theorem densityPurity_nonneg {n : Type*} [Fintype n] [DecidableEq n] (ρ : DensityState n) :
    0 ≤ densityPurity ρ :=
  ρ.psd.trace_mul_nonneg ρ.psd

/-- Every `DensityState n` is a POVM effect matrix (`0 ≤ ρ ≤ 1`), derived directly from
`QuantumOnticFoundations.psd_le_trace_smul_one` (`CFP6`). -/
theorem density_isEffectMatrix {n : Type*} [Fintype n] [DecidableEq n] (ρ : DensityState n) :
    IsEffectMatrix ρ.mat := by
  refine ⟨ρ.psd, ?_⟩
  have h := psd_le_trace_smul_one ρ.psd
  rwa [ρ.trace_re, Complex.ofReal_one, one_smul] at h

/-- **Generalized Bloch Purity Ceiling (`densityPurity_le_one`):**
For every finite carrier `n` and `ρ : DensityState n`, `Tr(ρ²) ≤ 1`. -/
theorem densityPurity_le_one {n : Type*} [Fintype n] [DecidableEq n] (ρ : DensityState n) :
    densityPurity ρ ≤ 1 := by
  have h1sub : IsPosSemidef (1 - ρ.mat) := (density_isEffectMatrix ρ).2
  have hnonneg : 0 ≤ ((1 - ρ.mat) * ρ.mat).trace.re := h1sub.trace_mul_nonneg ρ.psd
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, ρ.trace_re] at hnonneg
  exact sub_nonneg.mp hnonneg

/-- **Generalized Bloch Purity Floor (`one_div_dim_le_densityPurity`):**
For every `d ≥ 1` and `ρ : DensityState (Fin d)`, `1 / d ≤ Tr(ρ²)`. -/
theorem one_div_dim_le_densityPurity {d : ℕ} (hd : 1 ≤ d) (ρ : DensityState (Fin d)) :
    1 / (d : ℝ) ≤ densityPurity ρ := by
  have hcard : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have htr : densityPurity ρ =
      ∑ i : Fin d, ∑ j : Fin d, ((ρ.mat i j).re ^ 2 + (ρ.mat i j).im ^ 2) := by
    unfold densityPurity
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [ρ.isHermitian.apply_conj i j, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  have hdiag_le : ∑ i : Fin d, (ρ.mat i i).re ^ 2 ≤ densityPurity ρ := by
    rw [htr]
    refine Finset.sum_le_sum fun i _ => ?_
    exact (le_add_of_nonneg_right (sq_nonneg (ρ.mat i i).im)).trans
      (Finset.single_le_sum
        (fun j _ => add_nonneg (sq_nonneg (ρ.mat i j).re) (sq_nonneg (ρ.mat i j).im))
        (Finset.mem_univ i))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ => (1 : ℝ)) (fun i => (ρ.mat i i).re)
  have hsum1 : (∑ _i : Fin d, (1 : ℝ) ^ 2) = (d : ℝ) := by simp
  have hsum_diag : (∑ i : Fin d, (1 : ℝ) * (ρ.mat i i).re) = 1 := by
    simp only [one_mul]
    have hre := ρ.trace_re
    simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using hre
  rw [hsum1, hsum_diag, one_pow] at hcs
  have hmul_le : 1 ≤ (d : ℝ) * densityPurity ρ :=
    hcs.trans (mul_le_mul_of_nonneg_left hdiag_le hcard.le)
  rw [div_le_iff₀ hcard]
  linarith

/-- Pure states saturate the purity ceiling: `Tr((|ψ⟩⟨ψ|)²) = 1`. -/
theorem densityPurity_pure {n : Type*} [Fintype n] [DecidableEq n]
    (ψ : n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    densityPurity (DensityState.pure ψ hψ) = 1 := by
  unfold densityPurity
  rw [DensityState.pure_mul_trace]
  simp only [DensityState.pure]
  rw [OperationalSpace.Quantum.quadForm_vecMulVec, hψ, mul_one, Complex.one_re]

/-- Maximally mixed states saturate the purity floor: `Tr((I / d)²) = 1 / d`. -/
theorem densityPurity_maxMixed (d : ℕ) [Nonempty (Fin d)] :
    densityPurity (DensityState.maxMixed (Fin d)) = 1 / (d : ℝ) := by
  unfold densityPurity DensityState.maxMixed
  dsimp only
  simp only [Fintype.card_fin]
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have hcard := Fintype.card_pos (α := Fin d)
    rw [Fintype.card_fin] at hcard
    exact Nat.cast_pos.mpr hcard
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  have hcalc : ((1 : ℂ) / (d : ℂ)) * (((1 : ℂ) / (d : ℂ)) * (d : ℂ)) =
      ((1 / (d : ℝ) : ℝ) : ℂ) := by
    push_cast
    field_simp [hdC]
  rw [hcalc, Complex.ofReal_re]

/-- **Bipartite Kronecker Purity Multiplicative Law (`densityPurity_kronecker`):**
For any finite-dimensional density states `ρA` and `ρB`, `Tr((ρA ⊗ₖ ρB)²) = Tr(ρA²) * Tr(ρB²)`. -/
theorem densityPurity_kronecker {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρA : DensityState m) (ρB : DensityState n) :
    densityPurity (DensityState.kronecker ρA ρB) = densityPurity ρA * densityPurity ρB := by
  unfold densityPurity
  change ((ρA.mat ⊗ₖ ρB.mat) * (ρA.mat ⊗ₖ ρB.mat)).trace.re =
    (ρA.mat * ρA.mat).trace.re * (ρB.mat * ρB.mat).trace.re
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Complex.mul_re,
    ρA.psd.trace_mul_im_zero ρA.psd, ρB.psd.trace_mul_im_zero ρB.psd]
  ring

/-- Arbitrary `d`-dimensional Busch POVM Born-state uniqueness (`Fin d`, `d ≥ 1`), joining `CFP6`. -/
theorem highDim_busch_born_rule_exists_unique {d : ℕ} (hd : 1 ≤ d)
    (m : EffectProbabilityMeasure (Fin d)) :
    ∃! ρ : DensityState (Fin d),
      ∀ E : Matrix (Fin d) (Fin d) ℂ, IsEffectMatrix E → m.eval E = (ρ.mat * E).trace.re :=
  @busch_born_rule_exists_unique (Fin d) inferInstance inferInstance
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩⟩ m

/-- Arbitrary `d`-dimensional operational Born-state uniqueness in `QuantumL3.quantumBaseNormSpace (Fin d)`. -/
theorem highDim_operational_effect_born_rule {d : ℕ} (hd : 1 ≤ d)
    (p : OperationalEffectProbability (Fin d)) :
    ∃! s : State (quantumBaseNormSpace (Fin d)),
      ∀ e : Effect (quantumBaseNormSpace (Fin d)), p.eval e = e.eval s :=
  @busch_operational_effect_born_rule (Fin d) inferInstance inferInstance
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩⟩ p

/-- Kronecker product of two POVM effect matrices is an effect matrix (`0 ≤ E ⊗ₖ F ≤ 1`). -/
theorem isEffectMatrix_kronecker {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {E : Matrix m m ℂ} {F : Matrix n n ℂ}
    (hE : IsEffectMatrix E) (hF : IsEffectMatrix F) :
    IsEffectMatrix (E ⊗ₖ F) := by
  refine ⟨hE.1.kronecker hF.1, ?_⟩
  have hdecomp : (1 : Matrix (m × n) (m × n) ℂ) - E ⊗ₖ F =
      ((1 : Matrix m m ℂ) - E) ⊗ₖ (1 : Matrix n n ℂ) + E ⊗ₖ ((1 : Matrix n n ℂ) - F) := by
    rw [← Matrix.one_kronecker_one]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kronecker_apply]
    ring
  rw [hdecomp]
  exact (hE.2.kronecker isPosSemidef_one).add (hE.1.kronecker hF.2)

/-- **Composite Local-Tomography Born Uniqueness (`highDim_composite_local_effect_tomography_unique`):**
On any composite `Fin d₁ × Fin d₂` (`d₁, d₂ ≥ 1`), an `EffectProbabilityMeasure` is uniquely
determined by a single `DensityState (Fin d₁ × Fin d₂)` using **only** product POVM effects
`E ⊗ₖ F`, joining `busch_born_rule_exists_unique` with `complex_local_tomography_holds_effects`. -/
theorem highDim_composite_local_effect_tomography_unique {d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (m : EffectProbabilityMeasure (Fin d₁ × Fin d₂)) :
    ∃! ρ : DensityState (Fin d₁ × Fin d₂),
      ∀ (E : Matrix (Fin d₁) (Fin d₁) ℂ) (F : Matrix (Fin d₂) (Fin d₂) ℂ),
        IsEffectMatrix E → IsEffectMatrix F →
        m.eval (E ⊗ₖ F) = (ρ.mat * (E ⊗ₖ F)).trace.re := by
  have hNonempty : Nonempty (Fin d₁ × Fin d₂) :=
    ⟨(⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd₁⟩,
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd₂⟩)⟩
  obtain ⟨ρ, hρ, _⟩ :=
    @busch_born_rule_exists_unique (Fin d₁ × Fin d₂) inferInstance inferInstance hNonempty m
  refine ⟨ρ, fun E F hE hF => hρ (E ⊗ₖ F) (isEffectMatrix_kronecker hE hF), fun ρ' hρ' => ?_⟩
  apply DensityState.ext
  have hHerm : (densityToState ρ').val = (densityToState ρ).val := by
    apply complex_local_tomography_holds_effects
    intro E F hE hF
    have h1 := hρ' E F hE hF
    have h2 := hρ (E ⊗ₖ F) (isEffectMatrix_kronecker hE hF)
    have heq : (ρ'.mat * (E ⊗ₖ F)).trace.re = (ρ.mat * (E ⊗ₖ F)).trace.re := h1.symm.trans h2
    change ((E ⊗ₖ F) * ρ'.mat).trace.re = ((E ⊗ₖ F) * ρ.mat).trace.re
    rw [Matrix.trace_mul_comm (E ⊗ₖ F) ρ'.mat, Matrix.trace_mul_comm (E ⊗ₖ F) ρ.mat]
    exact heq
  exact congrArg Subtype.val hHerm

/-! ## Section 3: Explicit Boundary Walls -/

/-- **Boundary Wall (i-a): Single-System Real Simulation Preserves PSD, Trace=1 & Probabilities.**
Every complex `DensityState n` embeds into `realQuantumBaseNormSpace (n × Fin 2)` preserving
real positive semidefiniteness, `trace = 1`, and unitary/POVM Born probabilities. -/
theorem real_single_system_psd_trace_preserved {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) (U E : Matrix n n ℂ) (hU : IsUnitary U)
    (hE : IsPosSemidef E) (h1E : IsPosSemidef (1 - E)) :
    RealIsPosSemidef (realifyState ρ).val.val ∧
    (realifyState ρ).val.val.trace = 1 ∧
    (realifyEffect E * (realifyMat U * (realifyState ρ).val.val * (realifyMat U)ᵀ)).trace ∈
      Set.Icc (0 : ℝ) 1 :=
  ⟨(realifyState ρ).pos, (realifyState ρ).unit_one,
    single_system_real_probability_bounds ρ U E hU hE h1E⟩

/-- Valid real density matrix (`RealIsPosSemidef` and `trace = 1`). -/
structure IsRealDensityMatrix {n : Type*} [Fintype n] (ρ : Matrix n n ℝ) : Prop where
  psd : RealIsPosSemidef ρ
  trace_one : ρ.trace = 1

/-- **Boundary Wall (i-b): Real Quantum Theory Fails Composite Local Tomography.**
Real symmetric density matrices preserve PSD and `trace = 1`, yet `K_1(d₁ d₂) > K_1(d₁) K_1(d₂)`
for all `d₁, d₂ ≥ 2`. -/
theorem real_composite_local_tomography_wall (d₁ d₂ : ℕ) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) :
    IsRealDensityMatrix realBlindStatePlus ∧
    IsRealDensityMatrix realBlindStateMinus ∧
    tomoDim 1 d₁ * tomoDim 1 d₂ < tomoDim 1 (d₁ * d₂) :=
  ⟨⟨realBlindStates_valid.1.1, realBlindStates_valid.1.2⟩,
   ⟨realBlindStates_valid.2.1, realBlindStates_valid.2.2⟩,
   tomoDim_real_strict_excess d₁ d₂ hd₁ hd₂⟩

/-- **Boundary Wall (i-c): Explicit Two-Qubit `Y ⊗ Y` Local-Tomography Blindness.**
`realBlindStatePlus` and `realBlindStateMinus` are distinct valid real density states that match
identically on every real symmetric product observable `A ⊗ₖ B` (`10 - 1 = 9` parameters), while
the hidden anti-symmetric product `realSigmaYTensorSigmaY` separates them (`+1` vs `-1`). -/
theorem real_two_qubit_y_tensor_y_blind_witness :
    realBlindStatePlus ≠ realBlindStateMinus ∧
    (∀ A B : RealSymMat (Fin 2), ((A.val ⊗ₖ B.val) * realBlindStatePlus).trace =
      ((A.val ⊗ₖ B.val) * realBlindStateMinus).trace) ∧
    (realSigmaYTensorSigmaY * realBlindStatePlus).trace ≠
      (realSigmaYTensorSigmaY * realBlindStateMinus).trace := by
  refine ⟨realBlindStates_ne, fun A B => realBlindStates_product_blind _ _ A.property B.property, ?_⟩
  rw [realBlindStates_global_separation.1, realBlindStates_global_separation.2]
  norm_num

/-- **Boundary Wall (ii-a): Non-Born Qubit Projective Valuation Extends to No Effect Measure.**
The `{0, 1}` orthogonal-projector valuation `nonBornProjectiveVal` at `d = 2` cannot be extended
to an additive `EffectProbabilityMeasure (Fin 2)`. -/
theorem nonBornProjectiveVal_not_effectMeasure :
    ¬ ∃ m : EffectProbabilityMeasure (Fin 2),
      ∀ P : Matrix (Fin 2) (Fin 2) ℂ, IsStarProjection P →
        m.eval P = nonBornProjectiveVal P := by
  rintro ⟨m, hm⟩
  obtain ⟨ρ, hρ, _⟩ := busch_born_rule_exists_unique m
  apply nonBornProjectiveVal_not_born
  refine ⟨ρ, fun P hP => ?_⟩
  rw [← hm P hP]
  exact hρ P ⟨isPosSemidef_of_starProjection hP,
    isPosSemidef_of_starProjection hP.one_sub⟩

/-- **Boundary Wall (ii-b): `d = 2` Non-Born Projector Wall vs. `d ≥ 3` Busch Sufficiency.**
In `d = 2`, restricting additivity to orthogonal projectors admits a `{0, 1}` non-Born valuation,
whereas full POVM effect additivity yields a unique Born `DensityState (Fin d)` for every `d ≥ 3`
(and indeed every `d ≥ 1` via `highDim_busch_born_rule_exists_unique`). -/
theorem dim_two_nonborn_wall_vs_busch_highdim {d : ℕ} (hd : 3 ≤ d)
    (m : EffectProbabilityMeasure (Fin d)) :
    (∃ v : OrthogonalProjectorValuation (Fin 2),
      ¬ ∃ ρ : DensityState (Fin 2), ∀ P : Matrix (Fin 2) (Fin 2) ℂ,
        IsStarProjection P → v.eval P = (ρ.mat * P).trace.re) ∧
    (∃! ρ : DensityState (Fin d),
      ∀ E : Matrix (Fin d) (Fin d) ℂ, IsEffectMatrix E → m.eval E = (ρ.mat * E).trace.re) :=
  ⟨qubit_projective_nonborn_valuation_exists,
    highDim_busch_born_rule_exists_unique (Nat.le_trans (by decide : 1 ≤ 3) hd) m⟩

end QuantumDeepFoundations
