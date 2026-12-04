import QuantumOperatorLayer
import OperationalSpace.Base
import OperationalSpace.Classicality
import OperationalSpace.Models.QuantumL3

/-!
# Born Rule Uniqueness & Non-Born Projective Valuation Wall (`QuantumOnticFoundations.BornRuleUniqueness`)

Module 3 of `QuantumOnticFoundations`: proves Busch's (2003) finite-dimensional POVM Gleason
theorem for arbitrary finite carriers (`busch_born_rule_exists_unique`) and its matrix-free
operational counterpart (`busch_operational_effect_born_rule`), contrasted with a sharp boundary
wall (`qubit_projective_nonborn_valuation_exists`) showing that specifically in dimension `d = 2`
(`Fin 2`), restricting additivity to orthogonal projectors admits a `{0, 1}`-valued
dispersion-free valuation that cannot arise from any `DensityState (Fin 2)`.

Main results:
1. `IsEffectMatrix` and `EffectProbabilityMeasure`: finite-dimensional POVM effect matrices
   `0 ≤ E ≤ 1` and additive probability measures on effect matrices (from which positivity and
   additivity yield real homogeneity without a separate continuity premise).
2. `psd_le_trace_smul_one` and `psd_scaled_isEffectMatrix`: Gram-factorization + Cauchy–Schwarz
   proof (zero spectral theorem) that `P ≤ (Tr P).re • 1` for every `IsPosSemidef P`, paired
   with a scalar-shift cone split into positive semidefinite differences and trace duality
   (`QuantumL3.rieszHerm`).
3. `busch_born_rule_exists_unique`: every `EffectProbabilityMeasure n` has a unique
   `DensityState n` realizing `m.eval E = (ρ.mat * E).trace.re` on all effect matrices.
4. `busch_operational_effect_born_rule`: the operational corollary for additive probability
   valuations on `OperationalSpace.Effect (quantumBaseNormSpace n)`.
5. `nonBornProjectiveVal` and `qubit_projective_nonborn_valuation_exists`: explicit `{0, 1}`-valued
   orthogonal-projector valuation on `Fin 2` (using tie-break sign `-(P 0 1).im` on the final
   coordinate) obeying `v 0 = 0`, `v 1 = 1`, and `v P + v (1 - P) = 1` for all `IsStarProjection P`,
   yet realized by no `DensityState (Fin 2)`.
-/

namespace QuantumOnticFoundations

open scoped Matrix BigOperators
open QuantumOperatorLayer OperationalSpace OperationalSpace.Models.QuantumL3

/-! ## Section 1: Effect Matrices & Effect Probability Measures -/

/-- A square complex matrix `E` is a POVM effect matrix when `0 ≤ E ≤ 1` (`E` and `1 - E` are
both positive semidefinite). -/
def IsEffectMatrix {n : Type*} [Fintype n] [DecidableEq n] (E : Matrix n n ℂ) : Prop :=
  IsPosSemidef E ∧ IsPosSemidef (1 - E)

set_option genSizeOfSpec false in
/-- Additive probability measure on finite-dimensional effect matrices `0 ≤ E ≤ 1`. -/
structure EffectProbabilityMeasure (n : Type*) [Fintype n] [DecidableEq n] where
  eval : Matrix n n ℂ → ℝ
  nonneg : ∀ E, IsEffectMatrix E → 0 ≤ eval E
  eval_one : eval 1 = 1
  eval_add : ∀ E F, IsEffectMatrix E → IsEffectMatrix F → IsEffectMatrix (E + F) →
    eval (E + F) = eval E + eval F

theorem isEffectMatrix_zero {n : Type*} [Fintype n] [DecidableEq n] :
    IsEffectMatrix (0 : Matrix n n ℂ) :=
  ⟨isPosSemidef_zero, by simpa using isPosSemidef_one (n := n)⟩

theorem isEffectMatrix_one {n : Type*} [Fintype n] [DecidableEq n] :
    IsEffectMatrix (1 : Matrix n n ℂ) :=
  ⟨isPosSemidef_one, by simpa using isPosSemidef_zero (n := n)⟩

theorem isEffectMatrix_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    {E : Matrix n n ℂ} (hE : IsEffectMatrix E) : IsEffectMatrix (1 - E) :=
  ⟨hE.2, by simpa [sub_sub_cancel] using hE.1⟩

theorem isEffectMatrix_sub_of_le {n : Type*} [Fintype n] [DecidableEq n]
    {E F : Matrix n n ℂ} (hE : IsEffectMatrix E) (hF : IsEffectMatrix F)
    (hFE : IsPosSemidef (F - E)) : IsEffectMatrix (F - E) := by
  refine ⟨hFE, ?_⟩
  have h1 : (1 : Matrix n n ℂ) - (F - E) = (1 - F) + E := by abel
  rw [h1]
  exact hF.2.add hE.1

theorem isEffectMatrix_smul {n : Type*} [Fintype n] [DecidableEq n]
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {E : Matrix n n ℂ} (hE : IsEffectMatrix E) : IsEffectMatrix ((a : ℂ) • E) := by
  refine ⟨hE.1.smul_nonneg ha0, ?_⟩
  have h1 : (1 : Matrix n n ℂ) - (a : ℂ) • E =
      ((1 - a : ℝ) : ℂ) • (1 : Matrix n n ℂ) + (a : ℂ) • (1 - E) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [h1]
  exact (isPosSemidef_one.smul_nonneg (sub_nonneg.mpr ha1)).add (hE.2.smul_nonneg ha0)

theorem EffectProbabilityMeasure.eval_zero {n : Type*} [Fintype n] [DecidableEq n]
    (m : EffectProbabilityMeasure n) : m.eval 0 = 0 := by
  have hadd := m.eval_add 0 0 isEffectMatrix_zero isEffectMatrix_zero
    (by simpa using isEffectMatrix_zero (n := n))
  rw [zero_add] at hadd
  linarith

theorem EffectProbabilityMeasure.eval_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (m : EffectProbabilityMeasure n) {E : Matrix n n ℂ} (hE : IsEffectMatrix E) :
    m.eval E ≤ 1 := by
  have h1E : IsEffectMatrix (1 - E) := isEffectMatrix_one_sub hE
  have hsum : E + (1 - E) = 1 := add_sub_cancel E 1
  have hadd := m.eval_add E (1 - E) hE h1E (by rw [hsum]; exact isEffectMatrix_one)
  rw [hsum, m.eval_one] at hadd
  linarith [m.nonneg (1 - E) h1E]

theorem EffectProbabilityMeasure.eval_mono {n : Type*} [Fintype n] [DecidableEq n]
    (m : EffectProbabilityMeasure n) {E F : Matrix n n ℂ}
    (hE : IsEffectMatrix E) (hF : IsEffectMatrix F) (hFE : IsPosSemidef (F - E)) :
    m.eval E ≤ m.eval F := by
  have hdiff : IsEffectMatrix (F - E) := isEffectMatrix_sub_of_le hE hF hFE
  have hsum : E + (F - E) = F := add_sub_cancel E F
  have hadd := m.eval_add E (F - E) hE hdiff (by rw [hsum]; exact hF)
  rw [hsum] at hadd
  linarith [m.nonneg (F - E) hdiff]

theorem EffectProbabilityMeasure.eval_nsmul_aux {n : Type*} [Fintype n] [DecidableEq n]
    (m : EffectProbabilityMeasure n) {E : Matrix n n ℂ} (hE : IsEffectMatrix E)
    (k : ℕ) (hk : IsEffectMatrix ((k : ℂ) • E)) :
    ∀ j : ℕ, j ≤ k → m.eval ((j : ℂ) • E) = (j : ℝ) * m.eval E
  | 0, _ => by
      simp [m.eval_zero]
  | j + 1, hj => by
      have hjk : j ≤ k := Nat.le_of_succ_le hj
      have hkpos : (0 : ℝ) < (k : ℝ) := by
        exact_mod_cast Nat.lt_of_lt_of_le (Nat.succ_pos j) hj
      have hj0 : (0 : ℝ) ≤ (j : ℝ) / (k : ℝ) := div_nonneg (Nat.cast_nonneg j) (le_of_lt hkpos)
      have hj1 : (j : ℝ) / (k : ℝ) ≤ 1 := by
        rw [div_le_one hkpos]
        exact_mod_cast hjk
      have hj1_0 : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (k : ℝ) :=
        div_nonneg (Nat.cast_nonneg (j + 1)) (le_of_lt hkpos)
      have hj1_1 : ((j + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 := by
        rw [div_le_one hkpos]
        exact_mod_cast hj
      have hscaled_j : (((j : ℝ) / (k : ℝ) : ℝ) : ℂ) • ((k : ℂ) • E) = (j : ℂ) • E := by
        rw [smul_smul]
        congr 1
        have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos j) hj))
        push_cast
        field_simp [hkC]
      have hscaled_j1 : ((((j + 1 : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ) • ((k : ℂ) • E) = ((j + 1 : ℕ) : ℂ) • E := by
        rw [smul_smul]
        congr 1
        have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos j) hj))
        push_cast
        field_simp [hkC]
      have hEff_j : IsEffectMatrix ((j : ℂ) • E) := by
        rw [← hscaled_j]
        exact isEffectMatrix_smul hj0 hj1 hk
      have hEff_j1 : IsEffectMatrix (((j + 1 : ℕ) : ℂ) • E) := by
        rw [← hscaled_j1]
        exact isEffectMatrix_smul hj1_0 hj1_1 hk
      have hsum : (j : ℂ) • E + E = ((j + 1 : ℕ) : ℂ) • E := by
        ext a b
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
      have hadd := m.eval_add ((j : ℂ) • E) E hEff_j hE (by rw [hsum]; exact hEff_j1)
      rw [hsum] at hadd
      have ih := m.eval_nsmul_aux hE k hk j hjk
      rw [hadd, ih]
      push_cast
      ring

theorem EffectProbabilityMeasure.eval_nsmul {n : Type*} [Fintype n] [DecidableEq n]
    (m : EffectProbabilityMeasure n) {E : Matrix n n ℂ} (hE : IsEffectMatrix E)
    (k : ℕ) (hk : IsEffectMatrix ((k : ℂ) • E)) :
    m.eval ((k : ℂ) • E) = (k : ℝ) * m.eval E :=
  m.eval_nsmul_aux hE k hk k le_rfl

theorem EffectProbabilityMeasure.eval_rat_smul {n : Type*} [Fintype n] [DecidableEq n]
    (m : EffectProbabilityMeasure n) {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {E : Matrix n n ℂ} (hE : IsEffectMatrix E) :
    m.eval (((q : ℝ) : ℂ) • E) = (q : ℝ) * m.eval E := by
  have hd_pos : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
  have hdR_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr hd_pos
  have hdiv0 : (0 : ℝ) ≤ 1 / (q.den : ℝ) := by positivity
  have hdiv1 : 1 / (q.den : ℝ) ≤ 1 := by
    rw [div_le_one hdR_pos]
    exact_mod_cast hd_pos
  let F : Matrix n n ℂ := ((1 / (q.den : ℝ) : ℝ) : ℂ) • E
  have hF : IsEffectMatrix F := isEffectMatrix_smul hdiv0 hdiv1 hE
  have hdF_eq : ((q.den : ℕ) : ℂ) • F = E := by
    dsimp [F]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [Complex.real_smul]
    push_cast
    have hdC : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
    field_simp [hdC]
  have hmF : m.eval F = (1 / (q.den : ℝ)) * m.eval E := by
    have hmul := m.eval_nsmul hF q.den (by rw [hdF_eq]; exact hE)
    rw [hdF_eq] at hmul
    have hdR_ne : (q.den : ℝ) ≠ 0 := ne_of_gt hdR_pos
    field_simp [hdR_ne] at hmul ⊢
    linarith
  have hnum0 : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
  let a : ℕ := q.num.toNat
  have ha_eq : (a : ℤ) = q.num := Int.toNat_of_nonneg hnum0
  have hq_real : (q : ℝ) = (a : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, ← ha_eq, Int.cast_natCast]
  have haF_eq : ((a : ℕ) : ℂ) • F = (((q : ℝ) : ℂ) • E) := by
    dsimp [F]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [Complex.real_smul]
    have hqC : (q : ℂ) = (a : ℂ) / (q.den : ℂ) := by
      rw [← Complex.ofReal_ratCast, hq_real]
      push_cast
      rfl
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    have hdC : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
    rw [hqC]
    field_simp [hdC]
  have hq0R : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
  have hq1R : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
  have haF_eff : IsEffectMatrix (((a : ℕ) : ℂ) • F) := by
    rw [haF_eq]
    exact isEffectMatrix_smul hq0R hq1R hE
  have hres := m.eval_nsmul hF a haF_eff
  rw [haF_eq, hmF] at hres
  rw [hres, hq_real]
  ring

theorem EffectProbabilityMeasure.eval_smul_unit {n : Type*} [Fintype n] [DecidableEq n]
    (m : EffectProbabilityMeasure n) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {E : Matrix n n ℂ} (hE : IsEffectMatrix E) :
    m.eval ((a : ℂ) • E) = a * m.eval E := by
  by_cases ha_eq0 : a = 0
  · subst ha_eq0
    simp [m.eval_zero]
  by_cases ha_eq1 : a = 1
  · subst ha_eq1
    simp
  have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_eq0)
  have ha_lt1 : a < 1 := lt_of_le_of_ne ha1 ha_eq1
  have hE_nonneg : 0 ≤ m.eval E := m.nonneg E hE
  by_cases hE_zero : m.eval E = 0
  · have h_eff_a : IsEffectMatrix ((a : ℂ) • E) := isEffectMatrix_smul ha0 ha1 hE
    have h_le : m.eval ((a : ℂ) • E) ≤ m.eval E := by
      refine m.eval_mono h_eff_a hE ?_
      have hsub : E - (a : ℂ) • E = ((1 - a : ℝ) : ℂ) • E := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub,
          Complex.ofReal_one]
        ring
      rw [hsub]
      exact hE.1.smul_nonneg (sub_nonneg.mpr ha1)
    have h_ge : 0 ≤ m.eval ((a : ℂ) • E) := m.nonneg _ h_eff_a
    rw [hE_zero] at h_le ⊢
    linarith
  have hE_pos : 0 < m.eval E := lt_of_le_of_ne hE_nonneg (Ne.symm hE_zero)
  have h_eff_a : IsEffectMatrix ((a : ℂ) • E) := isEffectMatrix_smul ha0 ha1 hE
  apply le_antisymm
  · rcases lt_or_ge (a * m.eval E) (m.eval ((a : ℂ) • E)) with hgt | hle
    swap
    · exact hle
    exfalso
    let δ : ℝ := (m.eval ((a : ℂ) • E) - a * m.eval E) / m.eval E
    have hδ : 0 < δ := div_pos (sub_pos.mpr hgt) hE_pos
    have hlt_upper : a < min 1 (a + δ) := lt_min ha_lt1 (lt_add_of_pos_right a hδ)
    obtain ⟨q, hqa, hq_upper⟩ := exists_rat_btwn hlt_upper
    have hq0 : 0 ≤ q := by
      have h0R : (0 : ℝ) ≤ (q : ℝ) := le_trans ha0 (le_of_lt hqa)
      exact_mod_cast h0R
    have hq1 : q ≤ 1 := by
      have h1R : (q : ℝ) ≤ 1 := le_trans (le_of_lt hq_upper) (min_le_left _ _)
      exact_mod_cast h1R
    have hq_eff : IsEffectMatrix (((q : ℝ) : ℂ) • E) :=
      isEffectMatrix_smul (le_trans ha0 (le_of_lt hqa)) (le_trans (le_of_lt hq_upper) (min_le_left _ _)) hE
    have h_mono : m.eval ((a : ℂ) • E) ≤ m.eval (((q : ℝ) : ℂ) • E) := by
      refine m.eval_mono h_eff_a hq_eff ?_
      have hsub : ((q : ℝ) : ℂ) • E - (a : ℂ) • E = (((q : ℝ) - a : ℝ) : ℂ) • E := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub]
        ring
      rw [hsub]
      exact hE.1.smul_nonneg (sub_nonneg.mpr (le_of_lt hqa))
    rw [m.eval_rat_smul hq0 hq1 hE] at h_mono
    have hq_lt : (q : ℝ) < a + δ := lt_of_lt_of_le hq_upper (min_le_right _ _)
    have hmul_lt : (q : ℝ) * m.eval E < (a + δ) * m.eval E :=
      mul_lt_mul_of_pos_right hq_lt hE_pos
    have hsum_eq : (a + δ) * m.eval E = m.eval ((a : ℂ) • E) := by
      dsimp [δ]
      have hne : m.eval E ≠ 0 := ne_of_gt hE_pos
      field_simp [hne]
      ring
    linarith
  · rcases lt_or_ge (m.eval ((a : ℂ) • E)) (a * m.eval E) with hlt | hge
    swap
    · exact hge
    exfalso
    let δ : ℝ := (a * m.eval E - m.eval ((a : ℂ) • E)) / m.eval E
    have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) hE_pos
    have hgt_lower : max 0 (a - δ) < a := max_lt ha_pos (sub_lt_self a hδ)
    obtain ⟨p, hp_lower, hpa⟩ := exists_rat_btwn hgt_lower
    have hp0R : (0 : ℝ) ≤ (p : ℝ) := le_trans (le_max_left _ _) (le_of_lt hp_lower)
    have hp0 : 0 ≤ p := by exact_mod_cast hp0R
    have hp1 : p ≤ 1 := by
      have hp1R : (p : ℝ) ≤ 1 := le_trans (le_of_lt hpa) ha1
      exact_mod_cast hp1R
    have hp_eff : IsEffectMatrix (((p : ℝ) : ℂ) • E) :=
      isEffectMatrix_smul hp0R (le_trans (le_of_lt hpa) ha1) hE
    have h_mono : m.eval (((p : ℝ) : ℂ) • E) ≤ m.eval ((a : ℂ) • E) := by
      refine m.eval_mono hp_eff h_eff_a ?_
      have hsub : (a : ℂ) • E - ((p : ℝ) : ℂ) • E = ((a - (p : ℝ) : ℝ) : ℂ) • E := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub]
        ring
      rw [hsub]
      exact hE.1.smul_nonneg (sub_nonneg.mpr (le_of_lt hpa))
    rw [m.eval_rat_smul hp0 hp1 hE] at h_mono
    have hp_gt : a - δ < (p : ℝ) := lt_of_le_of_lt (le_max_right _ _) hp_lower
    have hmul_gt : (a - δ) * m.eval E < (p : ℝ) * m.eval E :=
      mul_lt_mul_of_pos_right hp_gt hE_pos
    have hsub_eq : (a - δ) * m.eval E = m.eval ((a : ℂ) • E) := by
      dsimp [δ]
      have hne : m.eval E ≠ 0 := ne_of_gt hE_pos
      field_simp [hne]
      ring
    linarith

/-! ## Section 2: Key Positivity Lemma (`psd_le_trace_smul_one`) -/

theorem quadForm_one_eq_sum_norm_sq {n : Type*} [Fintype n] (w : n → ℂ) :
    (star w ⬝ᵥ w).re = ∑ i : n, ‖w i‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((starRingEnd ℂ) (w i) * w i).re = ‖w i‖ ^ 2
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  ring

theorem trace_gram_left_re {n : Type*} [Fintype n] (L : Matrix n n ℂ) :
    (L * Lᴴ).trace.re = ∑ i : n, ∑ j : n, ‖L i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change (L i j * (starRingEnd ℂ) (L i j)).re = ‖L i j‖ ^ 2
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  ring

/-- **Key Positivity Lemma (`psd_le_trace_smul_one`):**
Every finite-dimensional positive semidefinite matrix `P` satisfies `P ≤ (Tr P).re • 1`, proved
purely via Gram factorization `P = L * Lᴴ` and Cauchy–Schwarz without spectral decomposition. -/
theorem psd_le_trace_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : IsPosSemidef P) :
    IsPosSemidef ((P.trace.re : ℂ) • (1 : Matrix n n ℂ) - P) := by
  refine ⟨(isHermitian_one.smul_real P.trace.re).sub hP.1, fun v => ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul]
  obtain ⟨L, rfl⟩ := hP.exists_gram
  have htr : (L * Lᴴ).trace.re = ∑ i : n, ∑ j : n, ‖L i j‖ ^ 2 := trace_gram_left_re L
  have hv_norm : (star v ⬝ᵥ v).re = ∑ i : n, ‖v i‖ ^ 2 := quadForm_one_eq_sum_norm_sq v
  have hq_gram : star v ⬝ᵥ ((L * Lᴴ) *ᵥ v) = star (Lᴴ *ᵥ v) ⬝ᵥ (Lᴴ *ᵥ v) := by
    calc
      star v ⬝ᵥ ((L * Lᴴ) *ᵥ v)
          = star v ⬝ᵥ (L *ᵥ (Lᴴ *ᵥ v)) := by rw [← Matrix.mulVec_mulVec]
      _ = (star v ᵥ* L) ⬝ᵥ (Lᴴ *ᵥ v) := Matrix.dotProduct_mulVec (star v) L (Lᴴ *ᵥ v)
      _ = star (Lᴴ *ᵥ v) ⬝ᵥ (Lᴴ *ᵥ v) := by
            rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  have hq_re : (star v ⬝ᵥ ((L * Lᴴ) *ᵥ v)).re = ∑ j : n, ‖(Lᴴ *ᵥ v) j‖ ^ 2 := by
    rw [hq_gram, quadForm_one_eq_sum_norm_sq]
  have hcs : ∀ j : n, ‖(Lᴴ *ᵥ v) j‖ ^ 2 ≤ (∑ i : n, ‖L i j‖ ^ 2) * ∑ i : n, ‖v i‖ ^ 2 := by
    intro j
    have hmul : (Lᴴ *ᵥ v) j = ∑ i : n, star (L i j) * v i := by
      simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
    have h1 : ‖(Lᴴ *ᵥ v) j‖ ≤ ∑ i : n, ‖L i j‖ * ‖v i‖ := by
      rw [hmul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, norm_star]
    have h2 : ‖(Lᴴ *ᵥ v) j‖ ^ 2 ≤ (∑ i : n, ‖L i j‖ * ‖v i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    exact h2.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖L i j‖) (fun i => ‖v i‖))
  have hsum_le : ∑ j : n, ‖(Lᴴ *ᵥ v) j‖ ^ 2 ≤
      (∑ i : n, ∑ j : n, ‖L i j‖ ^ 2) * ∑ i : n, ‖v i‖ ^ 2 := by
    calc
      ∑ j : n, ‖(Lᴴ *ᵥ v) j‖ ^ 2
          ≤ ∑ j : n, (∑ i : n, ‖L i j‖ ^ 2) * ∑ i : n, ‖v i‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => hcs j
      _ = (∑ j : n, ∑ i : n, ‖L i j‖ ^ 2) * ∑ i : n, ‖v i‖ ^ 2 := by
        rw [← Finset.sum_mul]
      _ = (∑ i : n, ∑ j : n, ‖L i j‖ ^ 2) * ∑ i : n, ‖v i‖ ^ 2 := by
        rw [Finset.sum_comm]
  rw [hq_re, htr, hv_norm]
  linarith

theorem psd_scaled_isEffectMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : IsPosSemidef P) {c : ℝ} (hc_pos : 0 < c) (hle : P.trace.re ≤ c) :
    IsEffectMatrix (((1 / c : ℝ) : ℂ) • P) := by
  refine ⟨hP.smul_nonneg (by positivity), ?_⟩
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
  have h1 : (1 : Matrix n n ℂ) - ((1 / c : ℝ) : ℂ) • P =
      ((1 / c : ℝ) : ℂ) • (((c - P.trace.re : ℝ) : ℂ) • (1 : Matrix n n ℂ) +
        ((P.trace.re : ℂ) • (1 : Matrix n n ℂ) - P)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_sub]
    field_simp [hc_ne]
    ring
  rw [h1]
  exact ((isPosSemidef_one.smul_nonneg (sub_nonneg.mpr hle)).add
    (psd_le_trace_smul_one hP)).smul_nonneg (by positivity)

/-! ## Section 3: Cone Extension & Busch's Finite-Dimensional Theorem -/

/-- Canonical extension of an `EffectProbabilityMeasure` to positive semidefinite matrices. -/
noncomputable def coneVal {n : Type*} [Fintype n] [DecidableEq n]
    (m : EffectProbabilityMeasure n) (P : Matrix n n ℂ) : ℝ :=
  (P.trace.re + 1) * m.eval (((1 / (P.trace.re + 1) : ℝ) : ℂ) • P)

theorem coneVal_eq_of_scale {n : Type*} [Fintype n] [DecidableEq n]
    (m : EffectProbabilityMeasure n) {P : Matrix n n ℂ} (hP : IsPosSemidef P)
    {c : ℝ} (hc_pos : 0 < c) (hle : P.trace.re ≤ c) :
    coneVal m P = c * m.eval (((1 / c : ℝ) : ℂ) • P) := by
  let d : ℝ := P.trace.re + 1
  have hd_pos : 0 < d := by linarith [hP.trace_nonneg]
  have hd_le : P.trace.re ≤ d := by linarith
  let M : ℝ := max c d
  have hM_pos : 0 < M := lt_of_lt_of_le hc_pos (le_max_left c d)
  have hc_le_M : c ≤ M := le_max_left c d
  have hd_le_M : d ≤ M := le_max_right c d
  have hM_ne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hM_pos)
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hd_pos)
  have hscale_c : (((c / M : ℝ) : ℂ)) • (((1 / c : ℝ) : ℂ) • P) = ((1 / M : ℝ) : ℂ) • P := by
    rw [smul_smul]
    congr 1
    push_cast
    field_simp [hM_ne, hc_ne]
  have hscale_d : (((d / M : ℝ) : ℂ)) • (((1 / d : ℝ) : ℂ) • P) = ((1 / M : ℝ) : ℂ) • P := by
    rw [smul_smul]
    congr 1
    push_cast
    field_simp [hM_ne, hd_ne]
  have hEc : IsEffectMatrix (((1 / c : ℝ) : ℂ) • P) := psd_scaled_isEffectMatrix hP hc_pos hle
  have hEd : IsEffectMatrix (((1 / d : ℝ) : ℂ) • P) := psd_scaled_isEffectMatrix hP hd_pos hd_le
  have h_eval_c := m.eval_smul_unit (div_nonneg (le_of_lt hc_pos) (le_of_lt hM_pos))
    ((div_le_one hM_pos).mpr hc_le_M) hEc
  have h_eval_d := m.eval_smul_unit (div_nonneg (le_of_lt hd_pos) (le_of_lt hM_pos))
    ((div_le_one hM_pos).mpr hd_le_M) hEd
  rw [hscale_c] at h_eval_c
  rw [hscale_d] at h_eval_d
  have hM_neR : M ≠ 0 := ne_of_gt hM_pos
  have hc_eq_M : c * m.eval (((1 / c : ℝ) : ℂ) • P) = M * m.eval (((1 / M : ℝ) : ℂ) • P) := by
    rw [h_eval_c]
    field_simp [hM_neR]
  have hd_eq_M : d * m.eval (((1 / d : ℝ) : ℂ) • P) = M * m.eval (((1 / M : ℝ) : ℂ) • P) := by
    rw [h_eval_d]
    field_simp [hM_neR]
  dsimp [coneVal]
  change d * m.eval (((1 / d : ℝ) : ℂ) • P) = c * m.eval (((1 / c : ℝ) : ℂ) • P)
  linarith

theorem coneVal_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (m : EffectProbabilityMeasure n) {P : Matrix n n ℂ} (hP : IsPosSemidef P) :
    0 ≤ coneVal m P := by
  have hd_pos : 0 < P.trace.re + 1 := by linarith [hP.trace_nonneg]
  have hEff : IsEffectMatrix (((1 / (P.trace.re + 1) : ℝ) : ℂ) • P) :=
    psd_scaled_isEffectMatrix hP hd_pos (by linarith)
  exact mul_nonneg (le_of_lt hd_pos) (m.nonneg _ hEff)

theorem coneVal_zero {n : Type*} [Fintype n] [DecidableEq n]
    (m : EffectProbabilityMeasure n) : coneVal m 0 = 0 := by
  simp [coneVal, m.eval_zero]

theorem coneVal_add {n : Type*} [Fintype n] [DecidableEq n]
    (m : EffectProbabilityMeasure n) {P Q : Matrix n n ℂ}
    (hP : IsPosSemidef P) (hQ : IsPosSemidef Q) :
    coneVal m (P + Q) = coneVal m P + coneVal m Q := by
  let c : ℝ := P.trace.re + Q.trace.re + 1
  have hc_pos : 0 < c := by linarith [hP.trace_nonneg, hQ.trace_nonneg]
  have hP_le : P.trace.re ≤ c := by linarith [hQ.trace_nonneg]
  have hQ_le : Q.trace.re ≤ c := by linarith [hP.trace_nonneg]
  have hPQ_tr : (P + Q).trace.re = P.trace.re + Q.trace.re := by
    rw [Matrix.trace_add, Complex.add_re]
  have hPQ_le : (P + Q).trace.re ≤ c := by linarith
  have hEP : IsEffectMatrix (((1 / c : ℝ) : ℂ) • P) := psd_scaled_isEffectMatrix hP hc_pos hP_le
  have hEQ : IsEffectMatrix (((1 / c : ℝ) : ℂ) • Q) := psd_scaled_isEffectMatrix hQ hc_pos hQ_le
  have hEPQ : IsEffectMatrix (((1 / c : ℝ) : ℂ) • (P + Q)) :=
    psd_scaled_isEffectMatrix (hP.add hQ) hc_pos hPQ_le
  have hsum : ((1 / c : ℝ) : ℂ) • P + ((1 / c : ℝ) : ℂ) • Q = ((1 / c : ℝ) : ℂ) • (P + Q) := by
    rw [smul_add]
  have hadd := m.eval_add _ _ hEP hEQ (by rw [hsum]; exact hEPQ)
  rw [hsum] at hadd
  rw [coneVal_eq_of_scale m (hP.add hQ) hc_pos hPQ_le,
    coneVal_eq_of_scale m hP hc_pos hP_le,
    coneVal_eq_of_scale m hQ hc_pos hQ_le, hadd]
  ring

theorem coneVal_smul {n : Type*} [Fintype n] [DecidableEq n]
    (m : EffectProbabilityMeasure n) {r : ℝ} (hr : 0 ≤ r)
    {P : Matrix n n ℂ} (hP : IsPosSemidef P) :
    coneVal m ((r : ℂ) • P) = r * coneVal m P := by
  by_cases hr0 : r = 0
  · subst hr0
    simp [coneVal_zero]
  have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  let c : ℝ := P.trace.re + 1
  have hc_pos : 0 < c := by linarith [hP.trace_nonneg]
  have hrc_pos : 0 < r * c := mul_pos hr_pos hc_pos
  have hrP_tr : ((r : ℂ) • P).trace.re = r * P.trace.re := by
    rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hrP_le : ((r : ℂ) • P).trace.re ≤ r * c := by
    rw [hrP_tr]
    exact mul_le_mul_of_nonneg_left (by dsimp [c]; linarith) hr
  have hscale : ((1 / (r * c) : ℝ) : ℂ) • ((r : ℂ) • P) = ((1 / c : ℝ) : ℂ) • P := by
    rw [smul_smul]
    congr 1
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
    push_cast
    field_simp [hrC, hcC]
  rw [coneVal_eq_of_scale m (hP.smul_nonneg hr) hrc_pos hrP_le, hscale]
  dsimp [coneVal, c]
  ring

theorem coneVal_of_effect {n : Type*} [Fintype n] [DecidableEq n]
    (m : EffectProbabilityMeasure n) {E : Matrix n n ℂ} (hE : IsEffectMatrix E) :
    coneVal m E = m.eval E := by
  let c : ℝ := E.trace.re + 1
  have hc_ge1 : 1 ≤ c := by linarith [hE.1.trace_nonneg]
  have hc_pos : 0 < c := by linarith
  have h0 : 0 ≤ 1 / c := by positivity
  have h1 : 1 / c ≤ 1 := (div_le_one hc_pos).mpr hc_ge1
  have hev := m.eval_smul_unit h0 h1 hE
  dsimp [coneVal]
  change c * m.eval (((1 / c : ℝ) : ℂ) • E) = m.eval E
  rw [hev]
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  field_simp [hc_ne]

theorem coneVal_sub_well_defined {n : Type*} [Fintype n] [DecidableEq n]
    (m : EffectProbabilityMeasure n) {P₁ Q₁ P₂ Q₂ : Matrix n n ℂ}
    (hP₁ : IsPosSemidef P₁) (hQ₁ : IsPosSemidef Q₁)
    (hP₂ : IsPosSemidef P₂) (hQ₂ : IsPosSemidef Q₂)
    (hEq : P₁ - Q₁ = P₂ - Q₂) :
    coneVal m P₁ - coneVal m Q₁ = coneVal m P₂ - coneVal m Q₂ := by
  have hsum : P₁ + Q₂ = P₂ + Q₁ := by
    calc
      P₁ + Q₂ = (P₁ - Q₁) + Q₁ + Q₂ := by abel
      _ = (P₂ - Q₂) + Q₁ + Q₂ := by rw [hEq]
      _ = P₂ + Q₁ := by abel
  have hc := congrArg (coneVal m) hsum
  rw [coneVal_add m hP₁ hQ₂, coneVal_add m hP₂ hQ₁] at hc
  linarith

/-- Linear extension of `coneVal m` to all Hermitian matrices `HermMat n`. -/
noncomputable def hermExtFun {n : Type*} [Fintype n] [DecidableEq n]
    (m : EffectProbabilityMeasure n) (X : HermMat n) : ℝ :=
  let P := Classical.choose ((quantumBaseNormSpace n).generating X)
  let Q := Classical.choose (Classical.choose_spec ((quantumBaseNormSpace n).generating X))
  coneVal m P.1 - coneVal m Q.1

theorem hermExtFun_eq_of_split {n : Type*} [Fintype n] [DecidableEq n]
    (m : EffectProbabilityMeasure n) (X : HermMat n)
    {P Q : Matrix n n ℂ} (hP : IsPosSemidef P) (hQ : IsPosSemidef Q) (hEq : X.1 = P - Q) :
    hermExtFun m X = coneVal m P - coneVal m Q := by
  have hgen := (quantumBaseNormSpace n).generating X
  let P₀ := Classical.choose hgen
  have hspec1 := Classical.choose_spec hgen
  let Q₀ := Classical.choose hspec1
  have hspec2 := Classical.choose_spec hspec1
  have hP₀ : IsPosSemidef P₀.1 := hspec2.1
  have hQ₀ : IsPosSemidef Q₀.1 := hspec2.2.1
  have hEq₀ : X.1 = P₀.1 - Q₀.1 := congrArg Subtype.val hspec2.2.2
  exact coneVal_sub_well_defined m hP₀ hQ₀ hP hQ (hEq₀.symm.trans hEq)

/-- Real linear functional on `HermMat n` extending an `EffectProbabilityMeasure`. -/
noncomputable def hermExtLinearMap {n : Type*} [Fintype n] [DecidableEq n]
    (m : EffectProbabilityMeasure n) : HermMat n →ₗ[ℝ] ℝ where
  toFun := hermExtFun m
  map_add' X Y := by
    obtain ⟨P₁, Q₁, hP₁, hQ₁, hX⟩ := (quantumBaseNormSpace n).generating X
    obtain ⟨P₂, Q₂, hP₂, hQ₂, hY⟩ := (quantumBaseNormSpace n).generating Y
    have hX1 : X.1 = P₁.1 - Q₁.1 := congrArg Subtype.val hX
    have hY1 : Y.1 = P₂.1 - Q₂.1 := congrArg Subtype.val hY
    have hXY : (X + Y).1 = (P₁.1 + P₂.1) - (Q₁.1 + Q₂.1) := by
      change X.1 + Y.1 = (P₁.1 + P₂.1) - (Q₁.1 + Q₂.1)
      rw [hX1, hY1]
      abel
    rw [hermExtFun_eq_of_split m (X + Y) (hP₁.add hP₂) (hQ₁.add hQ₂) hXY,
      hermExtFun_eq_of_split m X hP₁ hQ₁ hX1,
      hermExtFun_eq_of_split m Y hP₂ hQ₂ hY1,
      coneVal_add m hP₁ hP₂, coneVal_add m hQ₁ hQ₂]
    ring
  map_smul' r X := by
    obtain ⟨P, Q, hP, hQ, hX⟩ := (quantumBaseNormSpace n).generating X
    have hX1 : X.1 = P.1 - Q.1 := congrArg Subtype.val hX
    have hrX1 : (r • X).1 = (r : ℂ) • P.1 - (r : ℂ) • Q.1 := by
      rw [herm_smul_val, hX1, smul_sub]
    rw [hermExtFun_eq_of_split m X hP hQ hX1]
    by_cases hr : 0 ≤ r
    · rw [hermExtFun_eq_of_split m (r • X) (hP.smul_nonneg hr) (hQ.smul_nonneg hr) hrX1,
        coneVal_smul m hr hP, coneVal_smul m hr hQ]
      change _ = r * (coneVal m P.1 - coneVal m Q.1)
      ring
    · have hnr : 0 ≤ -r := neg_nonneg.mpr (le_of_lt (lt_of_not_ge hr))
      have hnrX1 : (r • X).1 = ((-r : ℝ) : ℂ) • Q.1 - ((-r : ℝ) : ℂ) • P.1 := by
        rw [hrX1]
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_neg]
        ring
      rw [hermExtFun_eq_of_split m (r • X) (hQ.smul_nonneg hnr) (hP.smul_nonneg hnr) hnrX1,
        coneVal_smul m hnr hQ, coneVal_smul m hnr hP]
      change _ = r * (coneVal m P.1 - coneVal m Q.1)
      ring

theorem hermExtLinearMap_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (m : EffectProbabilityMeasure n) {X : HermMat n} (hX : IsPosSemidef X.1) :
    0 ≤ hermExtLinearMap m X := by
  change 0 ≤ hermExtFun m X
  rw [hermExtFun_eq_of_split m X hX isPosSemidef_zero (sub_zero X.1).symm, coneVal_zero, sub_zero]
  exact coneVal_nonneg m hX

theorem hermExtLinearMap_effect {n : Type*} [Fintype n] [DecidableEq n]
    (m : EffectProbabilityMeasure n) {E : Matrix n n ℂ} (hE : IsEffectMatrix E) :
    hermExtLinearMap m ⟨E, hE.1.1⟩ = m.eval E := by
  change hermExtFun m ⟨E, hE.1.1⟩ = m.eval E
  rw [hermExtFun_eq_of_split m ⟨E, hE.1.1⟩ hE.1 isPosSemidef_zero (sub_zero E).symm,
    coneVal_zero, sub_zero, coneVal_of_effect m hE]

/-- **Busch's Finite-Dimensional POVM Gleason Theorem (`busch_born_rule_exists_unique`):**
Every additive probability measure on finite-dimensional effect matrices `0 ≤ E ≤ 1` is realized
by a unique `DensityState n` via the Born trace formula `m.eval E = (ρ.mat * E).trace.re`. -/
theorem busch_born_rule_exists_unique {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (m : EffectProbabilityMeasure n) :
    ∃! ρ : DensityState n, ∀ E : Matrix n n ℂ, IsEffectMatrix E → m.eval E = (ρ.mat * E).trace.re := by
  rcases ‹Nonempty n› with ⟨_⟩
  let φ : HermMat n →ₗ[ℝ] ℝ := hermExtLinearMap m
  let M : Matrix n n ℂ := rieszHerm φ
  have hM_psd : IsPosSemidef M := rieszHerm_psd_of_nonneg (fun X hX => hermExtLinearMap_nonneg m hX)
  have hM_eval : ∀ E : Matrix n n ℂ, IsEffectMatrix E → m.eval E = (M * E).trace.re := by
    intro E hE
    rw [← hermExtLinearMap_effect m hE]
    exact rieszHerm_eval φ ⟨E, hE.1.1⟩
  have hM_tr_re : M.trace.re = 1 := by
    have h1 := hM_eval 1 isEffectMatrix_one
    rw [m.eval_one, Matrix.mul_one] at h1
    exact h1.symm
  have hM_tr : M.trace = 1 := by
    rw [← hM_psd.1.trace_re_eq, hM_tr_re, Complex.ofReal_one]
  let ρ : DensityState n :=
    { mat := M
      psd := hM_psd
      trace_one := hM_tr }
  refine ⟨ρ, hM_eval, fun ρ' hρ' => ?_⟩
  apply DensityState.ext
  apply ρ'.isHermitian.ext_quadForm ρ.isHermitian
  intro v
  let P : Matrix n n ℂ := Matrix.vecMulVec v (star v)
  have hP : IsPosSemidef P := vecMulVec_self_isPosSemidef v
  let c : ℝ := P.trace.re + 1
  have hc_pos : 0 < c := by linarith [hP.trace_nonneg]
  have hE : IsEffectMatrix (((1 / c : ℝ) : ℂ) • P) :=
    psd_scaled_isEffectMatrix hP hc_pos (by dsimp [c]; linarith)
  have h1 := hρ' (((1 / c : ℝ) : ℂ) • P) hE
  have h2 := hM_eval (((1 / c : ℝ) : ℂ) • P) hE
  have htr_eq : (ρ'.mat * (((1 / c : ℝ) : ℂ) • P)).trace.re =
      (ρ.mat * (((1 / c : ℝ) : ℂ) • P)).trace.re :=
    h1.symm.trans h2
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at htr_eq
  have h1c_ne : (1 / c : ℝ) ≠ 0 := one_div_ne_zero (ne_of_gt hc_pos)
  have htr_P : (ρ'.mat * P).trace.re = (ρ.mat * P).trace.re :=
    mul_left_cancel₀ h1c_ne htr_eq
  rwa [trace_mul_vecMulVec ρ'.mat v, trace_mul_vecMulVec ρ.mat v] at htr_P

/-! ## Section 4: Operational Effect Born Rule Corollary -/

set_option genSizeOfSpec false in
/-- Additive probability valuation on operational effects `Effect (quantumBaseNormSpace n)`. -/
structure OperationalEffectProbability (n : Type*) [Fintype n] [DecidableEq n] where
  eval : Effect (quantumBaseNormSpace n) → ℝ
  nonneg : ∀ e, 0 ≤ eval e
  eval_unit : eval (Effect.unitEff (quantumBaseNormSpace n)) = 1
  eval_add : ∀ e f g : Effect (quantumBaseNormSpace n),
    g.form = e.form + f.form → eval g = eval e + eval f

theorem rieszHerm_effect_isEffectMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (e : Effect (quantumBaseNormSpace n)) : IsEffectMatrix (rieszHerm e.form) := by
  refine ⟨rieszHerm_psd_of_nonneg (fun X hX => e.nonneg_on_pos hX), ?_⟩
  rw [← rieszHerm_unit_sub e.form]
  exact rieszHerm_psd_of_nonneg (fun X hX => e.complement.nonneg_on_pos hX)

theorem effectOfMatrix_rieszHerm {n : Type*} [Fintype n] [DecidableEq n]
    (e : Effect (quantumBaseNormSpace n)) :
    effectOfMatrix (rieszHerm e.form)
      (rieszHerm_effect_isEffectMatrix e).1 (rieszHerm_effect_isEffectMatrix e).2 = e := by
  apply Effect.ext
  ext X
  exact (rieszHerm_eval e.form X).symm

/-- **Operational Busch Corollary (`busch_operational_effect_born_rule`):**
Every additive probability valuation on `Effect (quantumBaseNormSpace n)` is uniquely represented
by an operational normalized state `s : State (quantumBaseNormSpace n)` via `e.eval s`. -/
theorem busch_operational_effect_born_rule {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (p : OperationalEffectProbability n) :
    ∃! s : State (quantumBaseNormSpace n),
      ∀ e : Effect (quantumBaseNormSpace n), p.eval e = e.eval s := by
  let m : EffectProbabilityMeasure n :=
    { eval := fun E =>
        @dite ℝ (IsEffectMatrix E) (Classical.propDecidable _)
          (fun hE => p.eval (effectOfMatrix E hE.1 hE.2)) (fun _ => 0)
      nonneg := fun E hE => by
        rw [dif_pos hE]
        exact p.nonneg _
      eval_one := by
        rw [dif_pos isEffectMatrix_one]
        have h1 : effectOfMatrix (1 : Matrix n n ℂ) isEffectMatrix_one.1 isEffectMatrix_one.2 =
            Effect.unitEff (quantumBaseNormSpace n) := by
          apply Effect.ext
          ext X
          change ((1 : Matrix n n ℂ) * X.1).trace.re = X.1.trace.re
          rw [Matrix.one_mul]
        rw [h1, p.eval_unit]
      eval_add := fun E F hE hF hEF => by
        rw [dif_pos hE, dif_pos hF, dif_pos hEF]
        refine p.eval_add (effectOfMatrix E hE.1 hE.2) (effectOfMatrix F hF.1 hF.2)
          (effectOfMatrix (E + F) hEF.1 hEF.2) ?_
        ext X
        exact (traceForm_add_apply E F X).symm }
  obtain ⟨ρ, hρ, huniq⟩ := busch_born_rule_exists_unique m
  refine ⟨densityToState ρ, ?_, fun s hs => ?_⟩
  · intro e
    have hE := rieszHerm_effect_isEffectMatrix e
    have hm := hρ (rieszHerm e.form) hE
    have hm_val : m.eval (rieszHerm e.form) = p.eval e := by
      dsimp [m]
      rw [dif_pos hE, effectOfMatrix_rieszHerm e]
    rw [← hm_val, hm, Matrix.trace_mul_comm]
    exact (rieszHerm_eval e.form (densityToState ρ).val).symm
  · have hρ' : ∀ E : Matrix n n ℂ, IsEffectMatrix E →
        m.eval E = ((stateToDensity s).mat * E).trace.re := by
      intro E hE
      dsimp [m]
      rw [dif_pos hE, hs (effectOfMatrix E hE.1 hE.2), Matrix.trace_mul_comm]
      rfl
    have hEq : stateToDensity s = ρ := huniq (stateToDensity s) hρ'
    rw [← densityToState_stateToDensity s, hEq]

/-! ## Section 5: Sharp Boundary Wall — Non-Born Projective Valuation on `Fin 2` -/

/-- Z-component of the Bloch-difference vector `(P 0 0).re - (P 1 1).re` on `Fin 2`. -/
noncomputable def blochZ (P : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (P 0 0).re - (P 1 1).re

/-- Dispersion-free `{0, 1}`-valued valuation on `2 × 2` matrices defined by the lexicographic
sign of the Bloch vector `(z, x, y)` and `(P 0 0).re` on scalar multiples of `1`. -/
noncomputable def nonBornProjectiveVal (P : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  if blochZ P ≠ 0 then (if 0 < blochZ P then 1 else 0)
  else if (P 0 1).re ≠ 0 then (if 0 < (P 0 1).re then 1 else 0)
  else if (P 0 1).im ≠ 0 then (if 0 < -(P 0 1).im then 1 else 0)
  else if 1 ≤ (P 0 0).re then 1 else 0

theorem nonBornProjectiveVal_zero : nonBornProjectiveVal 0 = 0 := by
  simp [nonBornProjectiveVal, blochZ]

theorem nonBornProjectiveVal_one : nonBornProjectiveVal 1 = 1 := by
  simp [nonBornProjectiveVal, blochZ]

theorem nonBornProjectiveVal_mem_zero_one (P : Matrix (Fin 2) (Fin 2) ℂ) :
    nonBornProjectiveVal P ∈ ({0, 1} : Set ℝ) := by
  unfold nonBornProjectiveVal
  split_ifs <;> simp

theorem nonBornProjectiveVal_projZ0 : nonBornProjectiveVal projZ0 = 1 := by
  have hz : blochZ projZ0 = 1 := by simp [blochZ, projZ0]
  simp [nonBornProjectiveVal, hz]

theorem nonBornProjectiveVal_projXPlus : nonBornProjectiveVal projXPlus = 1 := by
  have hz : blochZ projXPlus = 0 := by simp [blochZ, projXPlus]
  have hx : (projXPlus 0 1).re = 1 / 2 := by simp [projXPlus]
  simp [nonBornProjectiveVal, hz, hx]

theorem starProjection_scalar_diag_zero_or_one
    {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : IsStarProjection P)
    (hx : (P 0 1).re = 0) (hy : (P 0 1).im = 0) :
    (P 0 0).re = 0 ∨ (P 0 0).re = 1 := by
  have hHerm : IsHermitian P := isHermitian_of_starProjection hP
  have h00_im : (P 0 0).im = 0 := hHerm.diag_im_zero 0
  have h01 : P 0 1 = 0 := Complex.ext (by simpa using hx) (by simpa using hy)
  have h10 : P 1 0 = 0 := by
    rw [hHerm.apply_conj 0 1, h01, star_zero]
  have hsq := congrFun (congrFun hP.isIdempotentElem 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, mul_zero, add_zero] at hsq
  have hsq_re := congrArg Complex.re hsq
  have h00_eq : P 0 0 = ((P 0 0).re : ℂ) := Complex.ext rfl (by simpa using h00_im)
  rw [h00_eq, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re] at hsq_re
  have hfac : (P 0 0).re * ((P 0 0).re - 1) = 0 := by linarith
  have hcases := mul_eq_zero.mp hfac
  rcases hcases with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

theorem nonBornProjectiveVal_add_complement
    {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : IsStarProjection P) :
    nonBornProjectiveVal P + nonBornProjectiveVal (1 - P) = 1 := by
  have hz_sub : blochZ (1 - P) = -blochZ P := by
    simp [blochZ]
  have hx_sub : ((1 - P) 0 1).re = -(P 0 1).re := by simp
  have hy_sub : ((1 - P) 0 1).im = -(P 0 1).im := by simp
  by_cases hz : blochZ P = 0
  · by_cases hx : (P 0 1).re = 0
    · by_cases hy : (P 0 1).im = 0
      · have h01 := starProjection_scalar_diag_zero_or_one hP hx hy
        rcases h01 with h0 | h1
        · simp [nonBornProjectiveVal, hz, hz_sub, hx, hy, h0]
        · simp [nonBornProjectiveVal, hz, hz_sub, hx, hy, h1]
      · have hne : (P 0 1).im ≠ 0 := hy
        have hne' : -(P 0 1).im ≠ 0 := neg_ne_zero.mpr hy
        simp only [nonBornProjectiveVal, hz, hz_sub, neg_zero, ne_eq, not_true_eq_false,
          ↓reduceIte, hx, hx_sub, hy_sub, neg_neg, hne, hne']
        rcases lt_or_gt_of_ne hy with hlt | hgt
        · have h1 : 0 < -(P 0 1).im := neg_pos.mpr hlt
          have h2 : ¬ 0 < (P 0 1).im := not_lt.mpr (le_of_lt hlt)
          simp [h1, h2]
        · have h1 : ¬ 0 < -(P 0 1).im := not_lt.mpr (neg_nonpos.mpr (le_of_lt hgt))
          have h2 : 0 < (P 0 1).im := hgt
          simp [h1, h2]
    · have hne : (P 0 1).re ≠ 0 := hx
      have hne' : -(P 0 1).re ≠ 0 := neg_ne_zero.mpr hx
      simp only [nonBornProjectiveVal, hz, hz_sub, neg_zero, ne_eq, not_true_eq_false,
        ↓reduceIte, hx_sub, hne, hne']
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · have h1 : ¬ 0 < (P 0 1).re := not_lt.mpr (le_of_lt hlt)
        have h2 : 0 < -(P 0 1).re := neg_pos.mpr hlt
        simp [h1, h2]
      · have h1 : 0 < (P 0 1).re := hgt
        have h2 : ¬ 0 < -(P 0 1).re := not_lt.mpr (neg_nonpos.mpr (le_of_lt hgt))
        simp [h1, h2]
  · have hne : blochZ P ≠ 0 := hz
    have hne' : -blochZ P ≠ 0 := neg_ne_zero.mpr hz
    simp only [nonBornProjectiveVal, hz_sub, ne_eq, hne, hne', not_false_eq_true, ↓reduceIte]
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · have h1 : ¬ 0 < blochZ P := not_lt.mpr (le_of_lt hlt)
      have h2 : 0 < -blochZ P := neg_pos.mpr hlt
      simp [h1, h2]
    · have h1 : 0 < blochZ P := hgt
      have h2 : ¬ 0 < -blochZ P := not_lt.mpr (neg_nonpos.mpr (le_of_lt hgt))
      simp [h1, h2]

theorem nonBornProjectiveVal_not_born :
    ¬ ∃ ρ : DensityState (Fin 2), ∀ P : Matrix (Fin 2) (Fin 2) ℂ,
      IsStarProjection P → nonBornProjectiveVal P = (ρ.mat * P).trace.re := by
  rintro ⟨ρ, hρ⟩
  have hZ0_proj : IsStarProjection projZ0 := pauliZProj_isOrthoProjFamily.1 true
  have hXp_proj : IsStarProjection projXPlus := pauliXProj_isOrthoProjFamily.1 true
  have hZ0 := hρ projZ0 hZ0_proj
  have hXp := hρ projXPlus hXp_proj
  rw [nonBornProjectiveVal_projZ0] at hZ0
  rw [nonBornProjectiveVal_projXPlus] at hXp
  have h00_re : (ρ.mat 0 0).re = 1 := by
    have htr : (ρ.mat * projZ0).trace = ρ.mat 0 0 := by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, projZ0]
    rw [htr] at hZ0
    exact hZ0.symm
  have htr_re : (ρ.mat 0 0).re + (ρ.mat 1 1).re = 1 := by
    have h := ρ.trace_re
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using h
  have h11_re : (ρ.mat 1 1).re = 0 := by linarith
  have h10_re : (ρ.mat 1 0).re = (ρ.mat 0 1).re := by
    rw [ρ.isHermitian.apply_conj 0 1]
    simp
  have h01_re : (ρ.mat 0 1).re = 0 := by
    by_contra hne
    let t : ℝ := -(1 / (ρ.mat 0 1).re)
    let v : Fin 2 → ℂ := ![1, (t : ℂ)]
    have hq := ρ.psd.2 v
    have hquad : (star v ⬝ᵥ (ρ.mat *ᵥ v)).re =
        (ρ.mat 0 0).re + 2 * t * (ρ.mat 0 1).re + t * t * (ρ.mat 1 1).re := by
      have hstar : star v = ![1, (t : ℂ)] := by
        ext i
        fin_cases i <;> simp [v]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hstar, v, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, mul_one,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        zero_mul]
      rw [h10_re]
      ring
    rw [hquad, h00_re, h11_re] at hq
    have hneg : 1 + 2 * t * (ρ.mat 0 1).re + t * t * 0 = -1 := by
      dsimp [t]
      field_simp [hne]
      ring
    linarith
  have hXp_tr : (ρ.mat * projXPlus).trace.re = 1 / 2 := by
    have htr : (ρ.mat * projXPlus).trace =
        (ρ.mat 0 0 + ρ.mat 0 1 + ρ.mat 1 0 + ρ.mat 1 1) * (1 / 2 : ℂ) := by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, projXPlus]
      ring
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [htr, hhalf, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    simp only [Complex.add_re, h00_re, h01_re, h10_re, h11_re]
    norm_num
  linarith

set_option genSizeOfSpec false in
/-- Dispersion-free `{0, 1}`-valued valuation on orthogonal projectors (`IsStarProjection`). -/
structure OrthogonalProjectorValuation (n : Type*) [Fintype n] [DecidableEq n] where
  eval : Matrix n n ℂ → ℝ
  eval_zero : eval 0 = 0
  eval_one : eval 1 = 1
  mem_zero_one : ∀ P : Matrix n n ℂ, IsStarProjection P → eval P ∈ ({0, 1} : Set ℝ)
  add_complement : ∀ P : Matrix n n ℂ, IsStarProjection P → eval P + eval (1 - P) = 1

/-- Explicit `{0, 1}`-valued orthogonal-projector valuation on `Fin 2`. -/
noncomputable def nonBornProjectiveValuation : OrthogonalProjectorValuation (Fin 2) where
  eval := nonBornProjectiveVal
  eval_zero := nonBornProjectiveVal_zero
  eval_one := nonBornProjectiveVal_one
  mem_zero_one := fun P _ => nonBornProjectiveVal_mem_zero_one P
  add_complement := fun _ hP => nonBornProjectiveVal_add_complement hP

/-- **Sharp Boundary Wall (`qubit_projective_nonborn_valuation_exists`):**
There exists a `{0, 1}`-valued orthogonal-projector valuation on `Fin 2` satisfying `eval 0 = 0`,
`eval 1 = 1`, `eval P ∈ {0, 1}`, and `eval P + eval (1 - P) = 1` for every orthogonal projector
`P`, yet realized by no `DensityState (Fin 2)`. -/
theorem qubit_projective_nonborn_valuation_exists :
    ∃ v : OrthogonalProjectorValuation (Fin 2),
      ¬ ∃ ρ : DensityState (Fin 2), ∀ P : Matrix (Fin 2) (Fin 2) ℂ,
        IsStarProjection P → v.eval P = (ρ.mat * P).trace.re := by
  refine ⟨nonBornProjectiveValuation, ?_⟩
  exact nonBornProjectiveVal_not_born

end QuantumOnticFoundations
