import InfiniteDimOperational.MeasureDonskerVaradhan
import InfiniteDimOperational.HighDimProbAndSmoothing
import StatisticalLearningBounds.PACBayes
import Mathlib.Tactic

/-!
# Information-Theoretic & Conditional Mutual Information Generalization (`StatisticalLearningBounds.InformationTheoreticCMI`)

Formalizes finite-sample information-theoretic generalization bounds via
`InfiniteDimOperational.measure_dv_gap_eq_kl` and Mathlib's `InformationTheory.klDiv`:

## Main Results

1. **Variational Sub-Gaussian KL Decoupling (`infoGen_decoupling_kl_bound`):**
   - For any probability measures `P_WS` and `P_W.prod P_S` with `P_WS ≪ P_W.prod P_S`, finite KL,
     and `σ`-sub-Gaussian centered observable `f`, proves:
     `|∫ p, f p ∂P_WS - ∫ p, f p ∂(P_W.prod P_S)| ≤ Real.sqrt (2 * σ ^ 2 * (klDiv P_WS (P_W.prod P_S)).toReal)`.

2. **Xu–Raginsky (2017) Mutual Information Generalization Bound (`infoGen_xu_raginsky_mi_bound`,
   `infoGen_xu_raginsky_bounded_loss_bound`):**
   - For `1 ≤ m` i.i.d. samples `S ~ draws D m` and `σ`-sub-Gaussian loss `ℓ w`, proves
     `|E_{P_{W,S}}[risk D (ℓ W) - empRisk S (ℓ W)]| ≤ Real.sqrt (2 * σ ^ 2 / m * (infoGen_mutualInfo P_WS).toReal)`.
   - Specializes to `[0, 1]`-bounded loss (`σ = 1 / 2`) yielding `Real.sqrt ((infoGen_mutualInfo P_WS).toReal / (2 * m))`.

3. **Steinke–Zakynthinou (2020) Supersample CMI Bound (`infoGen_steinke_zakynthinou_cmi_bound`):**
   - On supersample `Z_tilde : Fin m → Bool → Z` (`2m` i.i.d. draws from `D`) and uniform selector
     `U : Fin m → Bool`, proves for ANY Markov-kernel learner `Alg : Kernel (Fin m → Z) W`:
     `|E[risk D (ℓ W) - empRisk S (ℓ W)]| ≤ Real.sqrt (2 / m * (infoGen_cmi Alg D).toReal)`
     AND `(infoGen_cmi Alg D) ≤ ENNReal.ofReal (m * Real.log 2)` (always finite!).

4. **Deterministic Injective Learner MI vs. CMI Wall (`infoGen_deterministic_mi_infinite_cmi_finite_wall`):**
   - On `D = gaussianReal 0 1` (`m = 1`) and the deterministic memorizing learner `s ↦ s 0`,
     raw mutual information satisfies `infoGen_mutualInfo P_WS = ⊤`, whereas Steinke–Zakynthinou
     CMI remains finite and bounded by `Real.log 2` (`infoGen_cmi Alg D ≠ ⊤` and `≤ Real.log 2`).
-/

namespace StatisticalLearningBounds.InformationTheoreticCMI

open MeasureTheory ProbabilityTheory InformationTheory InfiniteDimOperational
open ProbabilisticLearning.Agnostic
open scoped BigOperators ENNReal NNReal Topology

/-! ## 1. Mutual Information & Variational Sub-Gaussian KL Decoupling -/

/-- Mutual information of a joint distribution `P : Measure (α × β)` defined as
`klDiv P (P.fst.prod P.snd)`. -/
noncomputable def infoGen_mutualInfo {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) : ℝ≥0∞ :=
  klDiv P (P.fst.prod P.snd)

/-- General Donsker–Varadhan sub-Gaussian decoupling inequality on any `[MeasurableSpace α]`:
`|∫ f dμ - ∫ f dν| ≤ Real.sqrt (2 * σ ^ 2 * (klDiv μ ν).toReal)` whenever `f - ∫ f dν` has
`σ^2`-sub-Gaussian MGF under `ν`. -/
theorem infoGen_abs_diff_le_sqrt_kl {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h_ac : μ ≪ ν) (h_kl : klDiv μ ν ≠ ⊤)
    (f : α → ℝ) (hfμ : Integrable f μ) {σ : ℝ} (hσ : 0 ≤ σ)
    (hSub : HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂ν) ⟨σ ^ 2, sq_nonneg σ⟩ ν) :
    |∫ x, f x ∂μ - ∫ y, f y ∂ν| ≤ Real.sqrt (2 * σ ^ 2 * (klDiv μ ν).toReal) := by
  let mν : ℝ := ∫ y, f y ∂ν
  let g : α → ℝ := fun x => f x - mν
  have hgμ : Integrable g μ := hfμ.sub (integrable_const mν)
  have hgIntEq : ∫ x, g x ∂μ = (∫ x, f x ∂μ) - mν := by
    rw [integral_sub hfμ (integrable_const mν), integral_const]
    simp [mν]
  have hQuadBound : ∀ t : ℝ, 0 < t →
      |∫ x, g x ∂μ| ≤ (klDiv μ ν).toReal / t + σ ^ 2 * t / 2 := by
    intro t ht
    have hPos : ∫ x, g x ∂μ ≤ (klDiv μ ν).toReal / t + σ ^ 2 * t / 2 := by
      have hDv := measure_dvObjective_le_riskSensitive μ ν g ht h_ac h_kl hgμ
        (hSub.integrable_exp_mul t)
      have hMgf := hSub.mgf_le t
      have hExpPos : 0 < ∫ x, Real.exp (t * g x) ∂ν :=
        integral_exp_pos (hSub.integrable_exp_mul t)
      have hLogLe : Real.log (∫ x, Real.exp (t * g x) ∂ν) ≤ σ ^ 2 * t ^ 2 / 2 := by
        have h1 := Real.log_le_log hExpPos hMgf
        rw [Real.log_exp] at h1
        simpa using h1
      have hRsvLe : measureRiskSensitive ν g t ≤ σ ^ 2 * t / 2 := by
        unfold measureRiskSensitive
        calc t⁻¹ * Real.log (∫ x, Real.exp (t * g x) ∂ν)
            ≤ t⁻¹ * (σ ^ 2 * t ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left hLogLe (inv_nonneg.mpr ht.le)
          _ = σ ^ 2 * t / 2 := by
              field_simp [ht.ne']
      unfold measureDVObjective at hDv
      have hKlDiv : (klDiv μ ν).toReal / t = t⁻¹ * (klDiv μ ν).toReal := by
        field_simp [ht.ne']
      linarith
    have hNeg : -(∫ x, g x ∂μ) ≤ (klDiv μ ν).toReal / t + σ ^ 2 * t / 2 := by
      have hSubNeg := hSub.neg
      have hDv := measure_dvObjective_le_riskSensitive μ ν (-g) ht h_ac h_kl hgμ.neg
        (hSubNeg.integrable_exp_mul t)
      have hMgf := hSubNeg.mgf_le t
      have hExpPos : 0 < ∫ x, Real.exp (t * (-g) x) ∂ν :=
        integral_exp_pos (hSubNeg.integrable_exp_mul t)
      have hLogLe : Real.log (∫ x, Real.exp (t * (-g) x) ∂ν) ≤ σ ^ 2 * t ^ 2 / 2 := by
        have h1 := Real.log_le_log hExpPos hMgf
        rw [Real.log_exp] at h1
        simpa using h1
      have hRsvLe : measureRiskSensitive ν (-g) t ≤ σ ^ 2 * t / 2 := by
        unfold measureRiskSensitive
        calc t⁻¹ * Real.log (∫ x, Real.exp (t * (-g) x) ∂ν)
            ≤ t⁻¹ * (σ ^ 2 * t ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left hLogLe (inv_nonneg.mpr ht.le)
          _ = σ ^ 2 * t / 2 := by
              field_simp [ht.ne']
      unfold measureDVObjective at hDv
      have hIntNeg : ∫ x, (-g) x ∂μ = -(∫ x, g x ∂μ) := integral_neg g
      have hKlDiv : (klDiv μ ν).toReal / t = t⁻¹ * (klDiv μ ν).toReal := by
        field_simp [ht.ne']
      linarith
    exact abs_le.mpr ⟨by linarith, hPos⟩
  rw [← hgIntEq]
  let kl : ℝ := (klDiv μ ν).toReal
  have hkl0 : 0 ≤ kl := ENNReal.toReal_nonneg
  by_cases hσ0 : σ = 0
  · subst hσ0
    have hZero : |∫ x, g x ∂μ| = 0 := by
      by_contra hNe
      have hPosAbs : 0 < |∫ x, g x ∂μ| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hNe)
      let t : ℝ := (2 * (kl + 1)) / |∫ x, g x ∂μ|
      have htPos : 0 < t := by positivity
      have hB := hQuadBound t htPos
      have hSimp : kl / t + 0 ^ 2 * t / 2 = (kl / (2 * (kl + 1))) * |∫ x, g x ∂μ| := by
        dsimp only [t]
        field_simp [hPosAbs.ne']
        ring
      have hHalf : kl / (2 * (kl + 1)) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      have hLt : (kl / (2 * (kl + 1))) * |∫ x, g x ∂μ| < |∫ x, g x ∂μ| := by
        nlinarith [hPosAbs, hHalf]
      linarith
    rw [hZero]
    positivity
  · have hσPos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
    by_cases hklZero : kl = 0
    · have hZero : |∫ x, g x ∂μ| = 0 := by
        by_contra hNe
        have hPosAbs : 0 < |∫ x, g x ∂μ| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hNe)
        let t : ℝ := |∫ x, g x ∂μ| / (σ ^ 2 + 1)
        have htPos : 0 < t := by positivity
        have hB := hQuadBound t htPos
        have hSimp : kl / t + σ ^ 2 * t / 2 =
            (σ ^ 2 / (2 * (σ ^ 2 + 1))) * |∫ x, g x ∂μ| := by
          dsimp only [t]
          rw [hklZero, zero_div, zero_add]
          field_simp
        have hHalf : σ ^ 2 / (2 * (σ ^ 2 + 1)) < 1 := by
          rw [div_lt_one (by positivity)]
          linarith [sq_nonneg σ]
        have hLt : (σ ^ 2 / (2 * (σ ^ 2 + 1))) * |∫ x, g x ∂μ| < |∫ x, g x ∂μ| := by
          nlinarith [hPosAbs, hHalf]
        linarith
      rw [hZero]
      exact Real.sqrt_nonneg _
    · have hklPos : 0 < kl := lt_of_le_of_ne hkl0 (Ne.symm hklZero)
      let t : ℝ := Real.sqrt (2 * kl / σ ^ 2)
      have htPos : 0 < t := Real.sqrt_pos.mpr (by positivity)
      have hB := hQuadBound t htPos
      have hSqEq : (kl / t + σ ^ 2 * t / 2) ^ 2 = 2 * σ ^ 2 * kl := by
        have htSq : t ^ 2 = 2 * kl / σ ^ 2 := Real.sq_sqrt (by positivity)
        have hA : (kl / t) ^ 2 = kl ^ 2 / (2 * kl / σ ^ 2) := by
          rw [div_pow, htSq]
        have hB' : (σ ^ 2 * t / 2) ^ 2 = σ ^ 4 * (2 * kl / σ ^ 2) / 4 := by
          rw [div_pow, mul_pow, htSq]
          ring
        have hMul : 2 * (kl / t) * (σ ^ 2 * t / 2) = σ ^ 2 * kl := by
          field_simp [htPos.ne']
        rw [add_sq, hA, hMul, hB']
        field_simp [hσPos.ne', hklPos.ne']
        ring
      have hRhsEq : kl / t + σ ^ 2 * t / 2 = Real.sqrt (2 * σ ^ 2 * kl) := by
        have hNN : 0 ≤ kl / t + σ ^ 2 * t / 2 := by positivity
        rw [← hSqEq, Real.sqrt_sq hNN]
      exact hB.trans_eq hRhsEq

/-- **Variational Sub-Gaussian KL Decoupling (`infoGen_decoupling_kl_bound`):**
For joint probability measure `P_WS : Measure (W × S)` and product `P_W.prod P_S` with
`P_WS ≪ P_W.prod P_S`, `klDiv P_WS (P_W.prod P_S) ≠ ⊤`, `f ∈ L¹(P_WS)`, and
`f - E_{P_W ⊗ P_S}[f]` `σ^2`-sub-Gaussian under `P_W.prod P_S`:
`|∫ p, f p ∂P_WS - ∫ p, f p ∂(P_W.prod P_S)| ≤ Real.sqrt (2 * σ ^ 2 * (klDiv P_WS (P_W.prod P_S)).toReal)`. -/
theorem infoGen_decoupling_kl_bound {W S : Type*} [MeasurableSpace W] [MeasurableSpace S]
    (P_WS : Measure (W × S)) (P_W : Measure W) (P_S : Measure S)
    [IsProbabilityMeasure P_WS] [IsProbabilityMeasure P_W] [IsProbabilityMeasure P_S]
    (h_ac : P_WS ≪ P_W.prod P_S) (h_kl : klDiv P_WS (P_W.prod P_S) ≠ ⊤)
    (f : W × S → ℝ) (hf : Integrable f P_WS) {σ : ℝ} (hσ : 0 ≤ σ)
    (hSub : HasSubgaussianMGF (fun p => f p - ∫ q, f q ∂(P_W.prod P_S))
      ⟨σ ^ 2, sq_nonneg σ⟩ (P_W.prod P_S)) :
    |∫ p, f p ∂P_WS - ∫ p, f p ∂(P_W.prod P_S)| ≤
      Real.sqrt (2 * σ ^ 2 * (klDiv P_WS (P_W.prod P_S)).toReal) :=
  infoGen_abs_diff_le_sqrt_kl P_WS (P_W.prod P_S) h_ac h_kl f hf hσ hSub

/-! ## 2. Xu–Raginsky (2017) Mutual Information Generalization Bound -/

theorem infoGen_abs_le_exp_add_exp_neg (u : ℝ) : |u| ≤ Real.exp u + Real.exp (-u) := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    linarith [Real.add_one_le_exp u, Real.exp_pos (-u)]
  · rw [abs_of_nonpos hu]
    linarith [Real.add_one_le_exp (-u), Real.exp_pos u]

theorem infoGen_empRisk_sub_risk_subgaussian {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] {m : ℕ} (hm : 1 ≤ m)
    (f : Z → ℝ) (hf : Measurable f) {σ : ℝ}
    (hSub : HasSubgaussianMGF (fun z => f z - risk D f) ⟨σ ^ 2, sq_nonneg σ⟩ D) :
    HasSubgaussianMGF (fun s : Fin m → Z => risk D f - empRisk s f)
      ⟨σ ^ 2 / (m : ℝ), div_nonneg (sq_nonneg σ) (Nat.cast_nonneg m)⟩ (draws D m) ∧
    ∫ s : Fin m → Z, (risk D f - empRisk s f) ∂(draws D m) = 0 := by
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let X : Z → ℝ := fun z => risk D f - f z
  have hSubNeg : HasSubgaussianMGF X ⟨σ ^ 2, sq_nonneg σ⟩ D := by
    refine hSub.neg.congr (ae_of_all _ fun z => ?_)
    change -(f z - risk D f) = risk D f - f z
    ring
  have hi : iIndepFun (fun (i : Fin m) (s : Fin m → Z) => X (s i)) (draws D m) :=
    iIndepFun_pi (μ := fun _ : Fin m => D) (X := fun _ => X) (fun _ => hSubNeg.aemeasurable)
  have hcoord : ∀ i : Fin m,
      HasSubgaussianMGF (fun s : Fin m → Z => X (s i)) ⟨σ ^ 2, sq_nonneg σ⟩ (draws D m) := by
    intro i
    have he := measurePreserving_eval (fun _ : Fin m => D) i
    exact HasSubgaussianMGF.of_map (X := X) (Y := Function.eval i)
      he.measurable.aemeasurable (he.map_eq.symm ▸ hSubNeg)
  have hSum : HasSubgaussianMGF (fun s : Fin m → Z => ∑ i : Fin m, X (s i))
      (∑ _i : Fin m, (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) (draws D m) :=
    HasSubgaussianMGF.sum_of_iIndepFun hi (s := Finset.univ)
      (c := fun _ : Fin m => (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) (fun i _ => hcoord i)
  have hSubAvg : HasSubgaussianMGF (fun s : Fin m → Z => risk D f - empRisk s f)
      ⟨σ ^ 2 / (m : ℝ), div_nonneg (sq_nonneg σ) (Nat.cast_nonneg m)⟩ (draws D m) := by
    refine ⟨fun t => ?_, fun t => ?_⟩
    · have hFunEq :
          (fun s : Fin m → Z => Real.exp ((t / (m : ℝ)) * ∑ i : Fin m, X (s i))) =
            fun s : Fin m → Z => Real.exp (t * (risk D f - empRisk s f)) := by
        funext s
        rw [← StatisticalLearningBounds.PACBayes.mul_risk_sub_empRisk_eq D hm f s t]
      rw [← hFunEq]
      exact hSum.integrable_exp_mul (t / (m : ℝ))
    · have hRaw := hSum.mgf_le (t / (m : ℝ))
      unfold mgf at hRaw ⊢
      have hFunEq :
          (fun s : Fin m → Z => Real.exp ((t / (m : ℝ)) * ∑ i : Fin m, X (s i))) =
            fun s : Fin m → Z => Real.exp (t * (risk D f - empRisk s f)) := by
        funext s
        rw [← StatisticalLearningBounds.PACBayes.mul_risk_sub_empRisk_eq D hm f s t]
      rw [hFunEq] at hRaw
      refine hRaw.trans_eq ?_
      congr 1
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        NNReal.coe_mul, NNReal.coe_natCast]
      change ((m : ℝ) * σ ^ 2) * (t / (m : ℝ)) ^ 2 / 2 = (σ ^ 2 / (m : ℝ)) * t ^ 2 / 2
      field_simp [hmPos.ne']
  have hMeanZero : ∫ s : Fin m → Z, (risk D f - empRisk s f) ∂(draws D m) = 0 := by
    have hIntSub : Integrable (fun z => f z - risk D f) D := hSub.integrable
    have hIntF : Integrable f D := by
      have hSumInt := hIntSub.add (integrable_const (risk D f))
      refine hSumInt.congr (ae_of_all D fun z => ?_)
      simp
    have hIntCoord : ∀ i : Fin m, Integrable (fun s : Fin m → Z => X (s i)) (draws D m) :=
      fun i => (hcoord i).integrable
    have hIntCoordMean : ∀ i : Fin m, ∫ s : Fin m → Z, X (s i) ∂(draws D m) = 0 := by
      intro i
      have he := measurePreserving_eval (fun _ : Fin m => D) i
      have hMapInt : ∫ s : Fin m → Z, X (s i) ∂(draws D m) = ∫ z : Z, X z ∂D := by
        have hMap := integral_map (μ := draws D m) (f := X) he.measurable.aemeasurable
          ((measurable_const :
            Measurable (fun _ : Z => risk D f)).sub hf).stronglyMeasurable.aestronglyMeasurable
        dsimp only [draws] at hMap
        rw [he.map_eq] at hMap
        exact hMap.symm
      rw [hMapInt]
      change ∫ z : Z, (risk D f - f z) ∂D = 0
      rw [integral_sub (integrable_const _) hIntF, integral_const]
      simp [risk]
    have hAvgEq : (fun s : Fin m → Z => risk D f - empRisk s f) =
        fun s => (m : ℝ)⁻¹ * ∑ i : Fin m, X (s i) := by
      funext s
      have h1 := StatisticalLearningBounds.PACBayes.mul_risk_sub_empRisk_eq D hm f s 1
      simpa [X, one_div] using h1
    rw [hAvgEq, integral_const_mul, integral_finsetSum Finset.univ fun i _ => hIntCoord i]
    simp [hIntCoordMean]
  exact ⟨hSubAvg, hMeanZero⟩

/-- **Xu–Raginsky (2017) Finite-Sample Mutual Information Generalization Bound
(`infoGen_xu_raginsky_mi_bound`):**
For `1 ≤ m` i.i.d. samples `S ~ draws D m`, joint law `P_WS : Measure (W × (Fin m → Z))` with
`P_WS.snd = draws D m`, `P_WS ≪ P_WS.fst.prod P_WS.snd`, `infoGen_mutualInfo P_WS ≠ ⊤`, and
`σ`-sub-Gaussian loss `ℓ w`:
`|∫ p, (risk D (ℓ p.1) - empRisk p.2 (ℓ p.1)) ∂P_WS| ≤ Real.sqrt (2 * σ ^ 2 / m * (infoGen_mutualInfo P_WS).toReal)`. -/
theorem infoGen_xu_raginsky_mi_bound {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] {m : ℕ} (hm : 1 ≤ m)
    (P_WS : Measure (W × (Fin m → Z))) [IsProbabilityMeasure P_WS]
    (hS : P_WS.snd = draws D m)
    (h_ac : P_WS ≪ P_WS.fst.prod P_WS.snd) (h_kl : infoGen_mutualInfo P_WS ≠ ⊤)
    (ℓ : W → Z → ℝ) (hMeas : Measurable (Function.uncurry ℓ))
    (hIntGap : Integrable (fun p : W × (Fin m → Z) => risk D (ℓ p.1) - empRisk p.2 (ℓ p.1)) P_WS)
    {σ : ℝ}
    (hSubW : ∀ w : W, HasSubgaussianMGF (fun z => ℓ w z - risk D (ℓ w))
      ⟨σ ^ 2, sq_nonneg σ⟩ D) :
    |∫ p : W × (Fin m → Z), (risk D (ℓ p.1) - empRisk p.2 (ℓ p.1)) ∂P_WS| ≤
      Real.sqrt (2 * σ ^ 2 / (m : ℝ) * (infoGen_mutualInfo P_WS).toReal) := by
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let P_prod : Measure (W × (Fin m → Z)) := P_WS.fst.prod (draws D m)
  have hProdEq : P_WS.fst.prod P_WS.snd = P_prod := by rw [hS]
  let gap : W × (Fin m → Z) → ℝ := fun p => risk D (ℓ p.1) - empRisk p.2 (ℓ p.1)
  have hRiskMeas : Measurable (fun w : W => risk D (ℓ w)) :=
    (hMeas.stronglyMeasurable.integral_prod_right').measurable
  have hEmpMeas : Measurable (fun p : W × (Fin m → Z) => empRisk p.2 (ℓ p.1)) := by
    unfold empRisk
    refine (Finset.measurable_fun_sum Finset.univ fun i _ =>
      hMeas.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).div_const
      (m : ℝ)
  have hGapMeas : Measurable gap := (hRiskMeas.comp measurable_fst).sub hEmpMeas
  have hCoord : ∀ w : W,
      HasSubgaussianMGF (fun s : Fin m → Z => gap (w, s))
        ⟨σ ^ 2 / (m : ℝ), div_nonneg (sq_nonneg σ) (Nat.cast_nonneg m)⟩ (draws D m) ∧
      ∫ s : Fin m → Z, gap (w, s) ∂(draws D m) = 0 := fun w =>
    infoGen_empRisk_sub_risk_subgaussian D hm (ℓ w)
      (hMeas.comp (measurable_const.prodMk measurable_id)) (hSubW w)
  have hGapIntProd : Integrable gap P_prod := by
    rw [integrable_prod_iff hGapMeas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun w => (hCoord w).1.integrable, ?_⟩
    have hNormMeas : Measurable (fun w : W => ∫ s : Fin m → Z, ‖gap (w, s)‖ ∂(draws D m)) :=
      (hGapMeas.norm.stronglyMeasurable.integral_prod_right').measurable
    refine integrable_of_measurable_bounded hNormMeas
      (C := 2 * Real.exp ((σ ^ 2 / (m : ℝ)) / 2)) fun w => ?_
    have hNonneg : 0 ≤ ∫ s : Fin m → Z, ‖gap (w, s)‖ ∂(draws D m) :=
      integral_nonneg fun _ => norm_nonneg _
    rw [abs_of_nonneg hNonneg]
    have hExp1 := (hCoord w).1.integrable_exp_mul 1
    have hExpNeg1 := (hCoord w).1.integrable_exp_mul (-1)
    have hMgf1 : ∫ s : Fin m → Z, Real.exp (1 * gap (w, s)) ∂(draws D m) ≤
        Real.exp ((σ ^ 2 / (m : ℝ)) * 1 ^ 2 / 2) := (hCoord w).1.mgf_le 1
    have hMgfNeg1 : ∫ s : Fin m → Z, Real.exp ((-1) * gap (w, s)) ∂(draws D m) ≤
        Real.exp ((σ ^ 2 / (m : ℝ)) * (-1) ^ 2 / 2) := (hCoord w).1.mgf_le (-1)
    calc ∫ s : Fin m → Z, ‖gap (w, s)‖ ∂(draws D m)
        ≤ ∫ s : Fin m → Z, (Real.exp (1 * gap (w, s)) + Real.exp ((-1) * gap (w, s)))
            ∂(draws D m) := by
          refine integral_mono (hCoord w).1.integrable.norm (hExp1.add hExpNeg1) fun s => ?_
          simpa [Real.norm_eq_abs, one_mul, neg_one_mul] using
            infoGen_abs_le_exp_add_exp_neg (gap (w, s))
      _ = (∫ s : Fin m → Z, Real.exp (1 * gap (w, s)) ∂(draws D m)) +
            ∫ s : Fin m → Z, Real.exp ((-1) * gap (w, s)) ∂(draws D m) :=
          integral_add hExp1 hExpNeg1
      _ ≤ Real.exp ((σ ^ 2 / (m : ℝ)) * 1 ^ 2 / 2) +
            Real.exp ((σ ^ 2 / (m : ℝ)) * (-1) ^ 2 / 2) := add_le_add hMgf1 hMgfNeg1
      _ = 2 * Real.exp ((σ ^ 2 / (m : ℝ)) / 2) := by ring_nf
  have hMeanProd : ∫ p, gap p ∂P_prod = 0 := by
    rw [integral_prod gap hGapIntProd]
    simp [(fun w => (hCoord w).2)]
  let σm : ℝ := Real.sqrt (σ ^ 2 / (m : ℝ))
  have hσm0 : 0 ≤ σm := Real.sqrt_nonneg _
  have hσmSq : σm ^ 2 = σ ^ 2 / (m : ℝ) := Real.sq_sqrt (by positivity)
  have hSubProd : HasSubgaussianMGF (fun p => gap p - ∫ q, gap q ∂P_prod)
      ⟨σm ^ 2, sq_nonneg σm⟩ P_prod := by
    have hEqSub : (fun p => gap p - ∫ q, gap q ∂P_prod) = gap := by
      funext p; rw [hMeanProd, sub_zero]
    rw [hEqSub]
    refine ⟨fun t => ?_, fun t => ?_⟩
    · have hExpMeas : Measurable (fun p : W × (Fin m → Z) => Real.exp (t * gap p)) :=
        Real.continuous_exp.measurable.comp (measurable_const.mul hGapMeas)
      rw [integrable_prod_iff hExpMeas.aestronglyMeasurable]
      refine ⟨ae_of_all _ fun w => (hCoord w).1.integrable_exp_mul t, ?_⟩
      have hNormMeas :
          Measurable (fun w : W => ∫ s : Fin m → Z, ‖Real.exp (t * gap (w, s))‖ ∂(draws D m)) :=
        (hExpMeas.norm.stronglyMeasurable.integral_prod_right').measurable
      refine integrable_of_measurable_bounded hNormMeas
        (C := Real.exp ((σ ^ 2 / (m : ℝ)) * t ^ 2 / 2)) fun w => ?_
      have hNonneg : 0 ≤ ∫ s : Fin m → Z, ‖Real.exp (t * gap (w, s))‖ ∂(draws D m) :=
        integral_nonneg fun _ => norm_nonneg _
      rw [abs_of_nonneg hNonneg]
      have hMgf := (hCoord w).1.mgf_le t
      simpa [mgf, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hMgf
    · unfold mgf
      have hExpMeas : Measurable (fun p : W × (Fin m → Z) => Real.exp (t * gap p)) :=
        Real.continuous_exp.measurable.comp (measurable_const.mul hGapMeas)
      have hExpInt : Integrable (fun p : W × (Fin m → Z) => Real.exp (t * gap p)) P_prod := by
        rw [integrable_prod_iff hExpMeas.aestronglyMeasurable]
        refine ⟨ae_of_all _ fun w => (hCoord w).1.integrable_exp_mul t, ?_⟩
        have hNormMeas :
            Measurable (fun w : W => ∫ s : Fin m → Z, ‖Real.exp (t * gap (w, s))‖ ∂(draws D m)) :=
          (hExpMeas.norm.stronglyMeasurable.integral_prod_right').measurable
        refine integrable_of_measurable_bounded hNormMeas
          (C := Real.exp ((σ ^ 2 / (m : ℝ)) * t ^ 2 / 2)) fun w => ?_
        have hNonneg : 0 ≤ ∫ s : Fin m → Z, ‖Real.exp (t * gap (w, s))‖ ∂(draws D m) :=
          integral_nonneg fun _ => norm_nonneg _
        rw [abs_of_nonneg hNonneg]
        simpa [mgf, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using (hCoord w).1.mgf_le t
      rw [integral_prod _ hExpInt]
      calc ∫ w, (∫ s, Real.exp (t * gap (w, s)) ∂(draws D m)) ∂P_WS.fst
          ≤ ∫ _w, Real.exp ((⟨σm ^ 2, sq_nonneg σm⟩ : ℝ≥0) * t ^ 2 / 2) ∂P_WS.fst := by
            refine integral_mono hExpInt.integral_prod_left (integrable_const _) fun w => ?_
            have hMgf := (hCoord w).1.mgf_le t
            simpa [mgf, hσmSq] using hMgf
        _ = Real.exp ((⟨σm ^ 2, sq_nonneg σm⟩ : ℝ≥0) * t ^ 2 / 2) := by simp [integral_const]
  have h_ac_prod : P_WS ≪ P_WS.fst.prod (draws D m) := by
    rw [← hS]
    exact h_ac
  have hDecouple := infoGen_decoupling_kl_bound P_WS P_WS.fst (draws D m)
    h_ac_prod (by unfold infoGen_mutualInfo at h_kl; rwa [hProdEq] at h_kl)
    gap hIntGap hσm0 hSubProd
  rw [hMeanProd, sub_zero] at hDecouple
  refine hDecouple.trans_eq ?_
  congr 1
  unfold infoGen_mutualInfo
  rw [hProdEq, hσmSq]
  ring

/-- Specialization of `infoGen_xu_raginsky_mi_bound` to `[0, 1]`-bounded losses (`σ = 1 / 2`),
yielding `|E[risk - empRisk]| ≤ Real.sqrt ((infoGen_mutualInfo P_WS).toReal / (2 * m))`. -/
theorem infoGen_xu_raginsky_bounded_loss_bound {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] {m : ℕ} (hm : 1 ≤ m)
    (P_WS : Measure (W × (Fin m → Z))) [IsProbabilityMeasure P_WS]
    (hS : P_WS.snd = draws D m)
    (h_ac : P_WS ≪ P_WS.fst.prod P_WS.snd) (h_kl : infoGen_mutualInfo P_WS ≠ ⊤)
    (ℓ : W → Z → ℝ) (hMeas : Measurable (Function.uncurry ℓ))
    (hBound : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1) :
    |∫ p : W × (Fin m → Z), (risk D (ℓ p.1) - empRisk p.2 (ℓ p.1)) ∂P_WS| ≤
      Real.sqrt ((infoGen_mutualInfo P_WS).toReal / (2 * (m : ℝ))) := by
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRiskMeas : Measurable (fun w : W => risk D (ℓ w)) :=
    (hMeas.stronglyMeasurable.integral_prod_right').measurable
  have hEmpMeas : Measurable (fun p : W × (Fin m → Z) => empRisk p.2 (ℓ p.1)) := by
    unfold empRisk
    refine (Finset.measurable_fun_sum Finset.univ fun i _ =>
      hMeas.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).div_const
      (m : ℝ)
  have hGapMeas : Measurable (fun p : W × (Fin m → Z) => risk D (ℓ p.1) - empRisk p.2 (ℓ p.1)) :=
    (hRiskMeas.comp measurable_fst).sub hEmpMeas
  have hIntGap : Integrable (fun p : W × (Fin m → Z) => risk D (ℓ p.1) - empRisk p.2 (ℓ p.1)) P_WS :=
    integrable_of_measurable_bounded hGapMeas (C := 1) fun p => by
      have hR : risk D (ℓ p.1) ∈ Set.Icc (0 : ℝ) 1 := by
        have hIntF := Integrable.of_mem_Icc 0 1
          (hMeas.comp (measurable_const.prodMk measurable_id)).aemeasurable (ae_of_all D (hBound p.1))
        refine ⟨integral_nonneg fun z => (hBound p.1 z).1, ?_⟩
        calc risk D (ℓ p.1) ≤ ∫ _z, (1 : ℝ) ∂D :=
              integral_mono hIntF (integrable_const (1 : ℝ)) fun z => (hBound p.1 z).2
          _ = 1 := by simp [integral_const]
      have hE : empRisk p.2 (ℓ p.1) ∈ Set.Icc (0 : ℝ) 1 := by
        unfold empRisk
        refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hBound p.1 (p.2 i)).1) hmPos.le, ?_⟩
        rw [div_le_one hmPos]
        calc ∑ i : Fin m, ℓ p.1 (p.2 i) ≤ ∑ _i : Fin m, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => (hBound p.1 (p.2 i)).2
          _ = (m : ℝ) := by simp
      exact abs_le.mpr ⟨by linarith [hR.1, hE.2], by linarith [hR.2, hE.1]⟩
  have hSubW : ∀ w : W, HasSubgaussianMGF (fun z => ℓ w z - risk D (ℓ w))
      ⟨(1 / 2 : ℝ) ^ 2, sq_nonneg (1 / 2 : ℝ)⟩ D := fun w => by
    have hEqC : (⟨(1 / 2 : ℝ) ^ 2, sq_nonneg (1 / 2 : ℝ)⟩ : ℝ≥0) = (1 / 4 : ℝ≥0) := by
      ext
      push_cast
      norm_num
    rw [hEqC]
    exact centered_loss_subgaussian D (ℓ w)
      (hMeas.comp (measurable_const.prodMk measurable_id)) (hBound w)
  have hBoundRaw := infoGen_xu_raginsky_mi_bound D hm P_WS hS h_ac h_kl ℓ hMeas hIntGap
    (σ := 1 / 2) hSubW
  refine hBoundRaw.trans_eq ?_
  congr 1
  ring

/-! ## 3. Steinke–Zakynthinou (2020) Supersample CMI Generalization Bound -/

/-- Fair Bernoulli measure on `Bool` (`1/2` at `false`, `1/2` at `true`). -/
noncomputable def infoGen_uniformBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

theorem infoGen_uniformBool_isProb : IsProbabilityMeasure infoGen_uniformBool :=
  ⟨by simp [infoGen_uniformBool, ENNReal.inv_two_add_inv_two]⟩

/-- Uniform selector distribution on `Fin m → Bool`. -/
noncomputable def infoGen_uniformBoolPi (m : ℕ) : Measure (Fin m → Bool) :=
  Measure.pi fun _ : Fin m => infoGen_uniformBool

theorem infoGen_uniformBoolPi_isProb (m : ℕ) : IsProbabilityMeasure (infoGen_uniformBoolPi m) := by
  haveI := infoGen_uniformBool_isProb
  unfold infoGen_uniformBoolPi
  exact inferInstance

theorem infoGen_uniformBoolPi_singleton {m : ℕ} (u : Fin m → Bool) :
    infoGen_uniformBoolPi m {u} = (2 : ℝ≥0∞)⁻¹ ^ m := by
  haveI := infoGen_uniformBool_isProb
  have hEq : ({u} : Set (Fin m → Bool)) = Set.univ.pi fun i => {u i} := by
    ext v
    simp [funext_iff]
  rw [infoGen_uniformBoolPi, hEq, Measure.pi_pi]
  have hAtom : ∀ b : Bool, infoGen_uniformBool {b} = (2 : ℝ≥0∞)⁻¹ := fun b => by
    cases b <;> simp [infoGen_uniformBool, one_div]
  simp [hAtom]

/-- Supersample distribution `2m` i.i.d. draws from `D` indexed by `Fin m → Bool → Z`. -/
noncomputable def infoGen_supersample {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) (m : ℕ) : Measure (Fin m → Bool → Z) :=
  Measure.pi fun _ : Fin m => Measure.pi fun _ : Bool => D

/-- Training sample selected from supersample `zTilde` by selector `u`. -/
def infoGen_selectTrain {m : ℕ} {Z : Type*}
    (zTilde : Fin m → Bool → Z) (u : Fin m → Bool) : Fin m → Z :=
  fun i => zTilde i (u i)

/-- Ghost/test sample selected from supersample `zTilde` by flipped selector `!u`. -/
def infoGen_selectGhost {m : ℕ} {Z : Type*}
    (zTilde : Fin m → Bool → Z) (u : Fin m → Bool) : Fin m → Z :=
  fun i => zTilde i (!(u i))

theorem infoGen_selectTrain_measurable {m : ℕ} {Z : Type*} [MeasurableSpace Z] :
    Measurable (fun p : (Fin m → Bool → Z) × (Fin m → Bool) =>
      infoGen_selectTrain p.1 p.2) := by
  rw [measurable_pi_iff]
  intro i
  have hEq : (fun p : (Fin m → Bool → Z) × (Fin m → Bool) => p.1 i (p.2 i)) =
      fun p => if p.2 i = true then p.1 i true else p.1 i false := by
    funext p
    cases (p.2 i) <;> rfl
  change Measurable (fun p : (Fin m → Bool → Z) × (Fin m → Bool) => p.1 i (p.2 i))
  rw [hEq]
  refine Measurable.ite ?_ ?_ ?_
  · exact (MeasurableSet.singleton true).preimage ((measurable_pi_apply i).comp measurable_snd)
  · exact (measurable_pi_apply true).comp ((measurable_pi_apply i).comp measurable_fst)
  · exact (measurable_pi_apply false).comp ((measurable_pi_apply i).comp measurable_fst)

theorem infoGen_selectGhost_measurable {m : ℕ} {Z : Type*} [MeasurableSpace Z] :
    Measurable (fun p : (Fin m → Bool → Z) × (Fin m → Bool) =>
      infoGen_selectGhost p.1 p.2) := by
  rw [measurable_pi_iff]
  intro i
  have hEq : (fun p : (Fin m → Bool → Z) × (Fin m → Bool) => p.1 i (!(p.2 i))) =
      fun p => if p.2 i = true then p.1 i false else p.1 i true := by
    funext p
    cases (p.2 i) <;> rfl
  change Measurable (fun p : (Fin m → Bool → Z) × (Fin m → Bool) => p.1 i (!(p.2 i)))
  rw [hEq]
  refine Measurable.ite ?_ ?_ ?_
  · exact (MeasurableSet.singleton true).preimage ((measurable_pi_apply i).comp measurable_snd)
  · exact (measurable_pi_apply false).comp ((measurable_pi_apply i).comp measurable_fst)
  · exact (measurable_pi_apply true).comp ((measurable_pi_apply i).comp measurable_fst)

/-- Conditional Markov kernel of `(U, W)` given supersample `Z_tilde` for learner `Alg`. -/
noncomputable def infoGen_condUWKernel {m : ℕ} {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z]
    (Alg : Kernel (Fin m → Z) W) : Kernel (Fin m → Bool → Z) ((Fin m → Bool) × W) :=
  (Kernel.const (Fin m → Bool → Z) (infoGen_uniformBoolPi m)) ⊗ₖ
    (Alg.comap (fun p : (Fin m → Bool → Z) × (Fin m → Bool) => infoGen_selectTrain p.1 p.2)
      infoGen_selectTrain_measurable)

/-- Conditional decoupled product kernel `(U_law) × (W | Z_tilde)` given `Z_tilde`. -/
noncomputable def infoGen_condProdKernel {m : ℕ} {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z]
    (Alg : Kernel (Fin m → Z) W) : Kernel (Fin m → Bool → Z) ((Fin m → Bool) × W) :=
  (Kernel.const (Fin m → Bool → Z) (infoGen_uniformBoolPi m)) ×ₖ
    (Kernel.snd (infoGen_condUWKernel Alg))

/-- Steinke–Zakynthinou conditional mutual information `I(W; U | Z_tilde) = I(U; W | Z_tilde)`. -/
noncomputable def infoGen_cmi {m : ℕ} {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z]
    (Alg : Kernel (Fin m → Z) W) (D : Measure Z) : ℝ≥0∞ :=
  klDiv (infoGen_supersample D m ⊗ₘ infoGen_condUWKernel Alg)
    (infoGen_supersample D m ⊗ₘ infoGen_condProdKernel Alg)

/-- Any probability measures `μ ≤ ENNReal.ofReal C • ν` (`1 ≤ C`) satisfy
`klDiv μ ν ≤ ENNReal.ofReal (Real.log C)`, `klDiv μ ν ≠ ⊤`, and `(klDiv μ ν).toReal ≤ Real.log C`. -/
theorem infoGen_klDiv_le_of_le_smul {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {C : ℝ} (hC : 1 ≤ C) (hLe : μ ≤ ENNReal.ofReal C • ν) :
    klDiv μ ν ≤ ENNReal.ofReal (Real.log C) ∧
    klDiv μ ν ≠ ⊤ ∧
    (klDiv μ ν).toReal ≤ Real.log C := by
  have hCPos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hKL : klDiv μ ν ≤ ENNReal.ofReal (Real.log C) := by
    rw [measure_klDiv_eq_iSup_bounded μ ν]
    refine iSup_le fun g => iSup_le fun hg => iSup_le fun ⟨B, hB⟩ => ?_
    have hgIntμ : Integrable g μ := integrable_of_measurable_bounded hg hB
    have hExpIntμ : Integrable (fun x => Real.exp (g x)) μ :=
      integrable_exp_of_measurable_bounded hg hB
    have hExpIntν : Integrable (fun x => Real.exp (g x)) ν :=
      integrable_exp_of_measurable_bounded hg hB
    have hJensen : Real.exp (∫ x, g x ∂μ) ≤ ∫ x, Real.exp (g x) ∂μ :=
      convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hgIntμ hExpIntμ
    have hLintLe :
        ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂μ ≤
          ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂ν := by
      calc ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂μ
          ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂(ENNReal.ofReal C • ν) :=
            lintegral_mono' hLe le_rfl
        _ = ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂ν := by
            rw [lintegral_smul_measure, smul_eq_mul]
    have hExpLe : ∫ x, Real.exp (g x) ∂μ ≤ C * ∫ x, Real.exp (g x) ∂ν := by
      have h1 := ofReal_integral_eq_lintegral_ofReal hExpIntμ
        (ae_of_all _ fun x => (Real.exp_pos _).le)
      have h2 := ofReal_integral_eq_lintegral_ofReal hExpIntν
        (ae_of_all _ fun x => (Real.exp_pos _).le)
      rw [← h1, ← h2, ← ENNReal.ofReal_mul hCPos.le] at hLintLe
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCPos.le
        (integral_nonneg fun _ => (Real.exp_pos _).le))).mp hLintLe
    have hExpPosν : 0 < ∫ x, Real.exp (g x) ∂ν := integral_exp_pos hExpIntν
    have hLog : ∫ x, g x ∂μ ≤ Real.log C + Real.log (∫ x, Real.exp (g x) ∂ν) := by
      have h1 := Real.log_le_log (Real.exp_pos _) (hJensen.trans hExpLe)
      rw [Real.log_exp, Real.log_mul hCPos.ne' hExpPosν.ne'] at h1
      exact h1
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hNeTop : klDiv μ ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL
  have hReal : (klDiv μ ν).toReal ≤ Real.log C := by
    have hLog0 : 0 ≤ Real.log C := Real.log_nonneg hC
    calc (klDiv μ ν).toReal
        ≤ (ENNReal.ofReal (Real.log C)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hKL
      _ = Real.log C := ENNReal.toReal_ofReal hLog0
  exact ⟨hKL, hNeTop, hReal⟩

/-- Universal Steinke–Zakynthinou CMI upper bound:
`infoGen_cmi Alg D ≤ ENNReal.ofReal (m * Real.log 2)` (always finite!). -/
theorem infoGen_cmi_le_m_log_two {m : ℕ} {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z]
    (Alg : Kernel (Fin m → Z) W) [IsMarkovKernel Alg]
    (D : Measure Z) [IsProbabilityMeasure D] :
    infoGen_cmi Alg D ≤ ENNReal.ofReal ((m : ℝ) * Real.log 2) ∧
    infoGen_cmi Alg D ≠ ⊤ ∧
    (infoGen_cmi Alg D).toReal ≤ (m : ℝ) * Real.log 2 := by
  haveI := infoGen_uniformBool_isProb
  haveI : IsProbabilityMeasure (infoGen_uniformBoolPi m) := infoGen_uniformBoolPi_isProb m
  haveI : IsProbabilityMeasure (infoGen_supersample D m) := by
    unfold infoGen_supersample
    haveI : ∀ _ : Fin m, IsProbabilityMeasure (Measure.pi fun _ : Bool => D) := fun _ => inferInstance
    exact inferInstance
  let κ := infoGen_condUWKernel Alg
  let η := infoGen_condProdKernel Alg
  have hκMarkov : IsMarkovKernel κ := by
    dsimp only [κ, infoGen_condUWKernel]
    infer_instance
  have hηMarkov : IsMarkovKernel η := by
    dsimp only [η, infoGen_condProdKernel]
    infer_instance
  haveI := hκMarkov
  haveI := hηMarkov
  have hPointLe : ∀ (zTilde : Fin m → Bool → Z) (E : Set ((Fin m → Bool) × W)),
      MeasurableSet E → κ zTilde E ≤ (2 : ℝ≥0∞) ^ m * η zTilde E := by
    intro zTilde E hE
    let slice : (Fin m → Bool) → Set W := fun u => (fun w => (u, w)) ⁻¹' E
    have hSliceMeas : ∀ u, MeasurableSet (slice u) := fun u =>
      hE.preimage (measurable_const.prodMk measurable_id)
    have hEUnion : E = ⋃ u ∈ (Finset.univ : Finset (Fin m → Bool)), ({u} : Set _) ×ˢ slice u := by
      ext ⟨u', w⟩
      simp [slice]
    have hDisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m → Bool)))
        (fun u => ({u} : Set _) ×ˢ slice u) := by
      intro u₁ _ u₂ _ hne
      dsimp [Function.onFun]
      rw [Set.disjoint_left]
      rintro ⟨u', w⟩ ⟨h1, _⟩ ⟨h2, _⟩
      simp only [Set.mem_singleton_iff] at h1 h2
      exact hne (h1.symm.trans h2)
    have hMeasUnion : ∀ u ∈ (Finset.univ : Finset (Fin m → Bool)),
        MeasurableSet (({u} : Set (Fin m → Bool)) ×ˢ slice u) := fun u _ =>
      (MeasurableSet.singleton u).prod (hSliceMeas u)
    have hSumκ : κ zTilde E = ∑ u : Fin m → Bool, κ zTilde (({u} : Set _) ×ˢ slice u) := by
      rw [hEUnion]
      exact measure_biUnion_finset hDisj hMeasUnion
    have hSumη : η zTilde E = ∑ u : Fin m → Bool, η zTilde (({u} : Set _) ×ˢ slice u) := by
      rw [hEUnion]
      exact measure_biUnion_finset hDisj hMeasUnion
    have hTerm : ∀ u : Fin m → Bool,
        κ zTilde (({u} : Set _) ×ˢ slice u) ≤
          (2 : ℝ≥0∞) ^ m * η zTilde (({u} : Set _) ×ˢ slice u) := by
      intro u
      have hSubSnd : ({u} : Set (Fin m → Bool)) ×ˢ slice u ⊆ Prod.snd ⁻¹' slice u := by
        rintro ⟨u', w⟩ ⟨_, hw⟩
        exact hw
      have hLeSnd : κ zTilde (({u} : Set _) ×ˢ slice u) ≤
          Kernel.snd κ zTilde (slice u) := by
        rw [Kernel.snd_apply' κ zTilde (hSliceMeas u)]
        exact measure_mono hSubSnd
      have hηVal : η zTilde (({u} : Set _) ×ˢ slice u) =
          (2 : ℝ≥0∞)⁻¹ ^ m * Kernel.snd κ zTilde (slice u) := by
        dsimp only [η, infoGen_condProdKernel]
        rw [Kernel.prod_apply, Measure.prod_prod, Kernel.const_apply, infoGen_uniformBoolPi_singleton u]
      rw [hηVal, ← mul_assoc, ← mul_pow,
        ENNReal.mul_inv_cancel (by positivity) (by simp), one_pow, one_mul]
      exact hLeSnd
    rw [hSumκ, hSumη, Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => hTerm u
  have hCompLe : infoGen_supersample D m ⊗ₘ κ ≤
      ENNReal.ofReal ((2 : ℝ) ^ m) • (infoGen_supersample D m ⊗ₘ η) := by
    intro E
    rw [Measure.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hOfRealPow : ENNReal.ofReal ((2 : ℝ) ^ m) = (2 : ℝ≥0∞) ^ m := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rw [hOfRealPow]
    let E' := toMeasurable (infoGen_supersample D m ⊗ₘ η) E
    have hE'Meas : MeasurableSet E' := measurableSet_toMeasurable _ _
    have hSub : E ⊆ E' := subset_toMeasurable _ _
    calc (infoGen_supersample D m ⊗ₘ κ) E
        ≤ (infoGen_supersample D m ⊗ₘ κ) E' := measure_mono hSub
      _ = ∫⁻ zTilde, κ zTilde (Prod.mk zTilde ⁻¹' E') ∂(infoGen_supersample D m) :=
          Measure.compProd_apply hE'Meas
      _ ≤ ∫⁻ zTilde, (2 : ℝ≥0∞) ^ m * η zTilde (Prod.mk zTilde ⁻¹' E')
            ∂(infoGen_supersample D m) := by
          refine lintegral_mono fun zTilde => ?_
          exact hPointLe zTilde (Prod.mk zTilde ⁻¹' E') (hE'Meas.preimage measurable_prodMk_left)
      _ = (2 : ℝ≥0∞) ^ m *
            ∫⁻ zTilde, η zTilde (Prod.mk zTilde ⁻¹' E') ∂(infoGen_supersample D m) :=
          lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hE'Meas)
      _ = (2 : ℝ≥0∞) ^ m * (infoGen_supersample D m ⊗ₘ η) E' := by
          rw [Measure.compProd_apply hE'Meas]
      _ = (2 : ℝ≥0∞) ^ m * (infoGen_supersample D m ⊗ₘ η) E := by
          rw [measure_toMeasurable]
  have hC : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hRes := infoGen_klDiv_le_of_le_smul (infoGen_supersample D m ⊗ₘ κ)
    (infoGen_supersample D m ⊗ₘ η) hC hCompLe
  have hLogEq : Real.log ((2 : ℝ) ^ m) = (m : ℝ) * Real.log 2 := Real.log_pow 2 m
  rw [hLogEq] at hRes
  exact hRes

/-- Measurable equivalence `(Fin m → Bool → Z) ≃ᵐ ((Fin m → Z) × (Fin m → Z))` induced by a
fixed selector `u : Fin m → Bool`. -/
noncomputable def infoGen_trainGhostEquiv {m : ℕ} {Z : Type*} [MeasurableSpace Z]
    (u : Fin m → Bool) : (Fin m → Bool → Z) ≃ᵐ ((Fin m → Z) × (Fin m → Z)) where
  toFun zTilde := (infoGen_selectTrain zTilde u, infoGen_selectGhost zTilde u)
  invFun p i b := if b = u i then p.1 i else p.2 i
  left_inv zTilde := by
    funext i b
    dsimp only [infoGen_selectTrain, infoGen_selectGhost]
    cases (u i) <;> cases b <;> rfl
  right_inv p := by
    apply Prod.ext <;>
      · funext i
        cases (u i) <;> simp [infoGen_selectTrain, infoGen_selectGhost]
  measurable_toFun :=
    (infoGen_selectTrain_measurable.comp (measurable_id.prodMk measurable_const)).prodMk
      (infoGen_selectGhost_measurable.comp (measurable_id.prodMk measurable_const))
  measurable_invFun := by
    rw [measurable_pi_iff]
    intro i
    rw [measurable_pi_iff]
    intro b
    by_cases hb : b = u i
    · simpa [hb] using (measurable_pi_apply i).comp measurable_fst
    · simpa [hb] using (measurable_pi_apply i).comp measurable_snd

theorem infoGen_measurePreserving_train_ghost {m : ℕ} {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] (u : Fin m → Bool) :
    MeasurePreserving (infoGen_trainGhostEquiv u) (infoGen_supersample D m)
      ((draws D m).prod (draws D m)) := by
  let boolToFin2 : Bool → Bool ≃ Fin 2 := fun b =>
    { toFun := fun x => if x = b then 0 else 1
      invFun := fun k => if k = 0 then b else !b
      left_inv := fun x => by cases b <;> cases x <;> rfl
      right_inv := fun k => by fin_cases k <;> cases b <;> rfl }
  have h1D : ∀ b : Bool,
      MeasurePreserving (fun f : Bool → Z => (f b, f (!b))) (Measure.pi fun _ : Bool => D)
        (D.prod D) := by
    intro b
    let eCongr := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => Z) (boolToFin2 b)
    have hmp1 : MeasurePreserving eCongr (Measure.pi fun _ : Bool => D)
        (Measure.pi fun _ : Fin 2 => D) :=
      measurePreserving_piCongrLeft (fun _ : Fin 2 => D) (boolToFin2 b)
    have hmp2 : MeasurePreserving (MeasurableEquiv.piFinTwo fun _ : Fin 2 => Z)
        (Measure.pi fun _ : Fin 2 => D) (D.prod D) :=
      measurePreserving_piFinTwo (fun _ : Fin 2 => D)
    have hComp := hmp2.comp hmp1
    convert hComp using 1
    funext f
    apply Prod.ext <;> cases b <;> rfl
  have hPi : MeasurePreserving
      (fun (zTilde : Fin m → Bool → Z) (i : Fin m) =>
        (zTilde i (u i), zTilde i (!(u i))))
      (infoGen_supersample D m) (Measure.pi fun _ : Fin m => D.prod D) :=
    measurePreserving_pi (fun _ : Fin m => Measure.pi fun _ : Bool => D)
      (fun _ : Fin m => D.prod D) (fun i => h1D (u i))
  have hSwap := (measurePreserving_arrowProdEquivProdArrow Z Z (Fin m)
    (fun _ => D) (fun _ => D)).comp hPi
  convert hSwap using 1

/-- **Steinke–Zakynthinou (2020) Supersample CMI Generalization Bound
(`infoGen_steinke_zakynthinou_cmi_bound`):**
For `1 ≤ m`, measurable `[0, 1]`-valued loss `ℓ : W → Z → ℝ`, and ANY Markov-kernel learner
`Alg : Kernel (Fin m → Z) W`:
`|∫ p : (Fin m → Z) × W, (risk D (ℓ p.2) - empRisk p.1 (ℓ p.2)) ∂((draws D m) ⊗ₘ Alg)| ≤ Real.sqrt (2 / m * (infoGen_cmi Alg D).toReal)`
and `infoGen_cmi Alg D ≤ ENNReal.ofReal (m * Real.log 2)`. -/
theorem infoGen_steinke_zakynthinou_cmi_bound {m : ℕ} (hm : 1 ≤ m) {W Z : Type*}
    [MeasurableSpace W] [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D]
    (Alg : Kernel (Fin m → Z) W) [IsMarkovKernel Alg]
    (ℓ : W → Z → ℝ) (hMeas : Measurable (Function.uncurry ℓ))
    (hBound : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1) :
    |∫ p : (Fin m → Z) × W, (risk D (ℓ p.2) - empRisk p.1 (ℓ p.2)) ∂((draws D m) ⊗ₘ Alg)| ≤
      Real.sqrt (2 / (m : ℝ) * (infoGen_cmi Alg D).toReal) ∧
    infoGen_cmi Alg D ≤ ENNReal.ofReal ((m : ℝ) * Real.log 2) := by
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  haveI := infoGen_uniformBool_isProb
  haveI : IsProbabilityMeasure (infoGen_uniformBoolPi m) := infoGen_uniformBoolPi_isProb m
  haveI : IsProbabilityMeasure (infoGen_supersample D m) := by
    unfold infoGen_supersample
    haveI : ∀ _ : Fin m, IsProbabilityMeasure (Measure.pi fun _ : Bool => D) := fun _ => inferInstance
    exact inferInstance
  let κ := infoGen_condUWKernel Alg
  let η := infoGen_condProdKernel Alg
  have hκMarkov : IsMarkovKernel κ := by dsimp only [κ, infoGen_condUWKernel]; infer_instance
  have hηMarkov : IsMarkovKernel η := by dsimp only [η, infoGen_condProdKernel]; infer_instance
  haveI := hκMarkov
  haveI := hηMarkov
  let μ : Measure ((Fin m → Bool → Z) × ((Fin m → Bool) × W)) := infoGen_supersample D m ⊗ₘ κ
  let ν : Measure ((Fin m → Bool → Z) × ((Fin m → Bool) × W)) := infoGen_supersample D m ⊗ₘ η
  let Δ_SZ : (Fin m → Bool → Z) × ((Fin m → Bool) × W) → ℝ := fun q =>
    empRisk (infoGen_selectGhost q.1 q.2.1) (ℓ q.2.2) -
      empRisk (infoGen_selectTrain q.1 q.2.1) (ℓ q.2.2)
  have hEmpMeas : ∀ (sel : (Fin m → Bool → Z) → (Fin m → Bool) → Fin m → Z),
      Measurable (fun p : (Fin m → Bool → Z) × (Fin m → Bool) => sel p.1 p.2) →
      Measurable (fun q : (Fin m → Bool → Z) × ((Fin m → Bool) × W) =>
        empRisk (sel q.1 q.2.1) (ℓ q.2.2)) := by
    intro sel hSel
    unfold empRisk
    refine (Finset.measurable_fun_sum Finset.univ fun i _ =>
      hMeas.comp ((measurable_snd.comp measurable_snd).prodMk
        ((measurable_pi_apply i).comp (hSel.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))))).div_const
      (m : ℝ)
  have hΔMeas : Measurable Δ_SZ :=
    (hEmpMeas infoGen_selectGhost infoGen_selectGhost_measurable).sub
      (hEmpMeas infoGen_selectTrain infoGen_selectTrain_measurable)
  have hΔBdd : ∀ q, |Δ_SZ q| ≤ 1 := fun q => by
    have hE1 : empRisk (infoGen_selectGhost q.1 q.2.1) (ℓ q.2.2) ∈ Set.Icc (0 : ℝ) 1 := by
      unfold empRisk
      refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hBound _ _).1) hmPos.le, ?_⟩
      rw [div_le_one hmPos]
      calc ∑ i : Fin m, ℓ q.2.2 (infoGen_selectGhost q.1 q.2.1 i)
          ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hBound _ _).2
        _ = (m : ℝ) := by simp
    have hE2 : empRisk (infoGen_selectTrain q.1 q.2.1) (ℓ q.2.2) ∈ Set.Icc (0 : ℝ) 1 := by
      unfold empRisk
      refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hBound _ _).1) hmPos.le, ?_⟩
      rw [div_le_one hmPos]
      calc ∑ i : Fin m, ℓ q.2.2 (infoGen_selectTrain q.1 q.2.1 i)
          ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hBound _ _).2
        _ = (m : ℝ) := by simp
    exact abs_le.mpr ⟨by linarith [hE1.1, hE2.2], by linarith [hE1.2, hE2.1]⟩
  have hCMIBound := infoGen_cmi_le_m_log_two Alg D
  have hKLNeTop : klDiv μ ν ≠ ⊤ := hCMIBound.2.1
  have hAC : μ ≪ ν := (klDiv_ne_top_iff.mp hKLNeTop).1
  have hIntμ : Integrable Δ_SZ μ := integrable_of_measurable_bounded hΔMeas hΔBdd
  have hCoordSubG : ∀ (zTilde : Fin m → Bool → Z) (w : W),
      HasSubgaussianMGF (fun u : Fin m → Bool => Δ_SZ (zTilde, (u, w)))
        ⟨1 / (m : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg m)⟩ (infoGen_uniformBoolPi m) ∧
      ∫ u : Fin m → Bool, Δ_SZ (zTilde, (u, w)) ∂(infoGen_uniformBoolPi m) = 0 := by
    intro zTilde w
    let X : Fin m → (Fin m → Bool) → ℝ := fun i u =>
      ℓ w (zTilde i (!(u i))) - ℓ w (zTilde i (u i))
    have hi : iIndepFun X (infoGen_uniformBoolPi m) :=
      iIndepFun_pi (μ := fun _ : Fin m => infoGen_uniformBool)
        (X := fun i b => ℓ w (zTilde i (!b)) - ℓ w (zTilde i b))
        (fun _ => (measurable_of_finite _).aemeasurable)
    have hcoord : ∀ i : Fin m,
        HasSubgaussianMGF (X i) (1 : ℝ≥0) (infoGen_uniformBoolPi m) := by
      intro i
      let g : Bool → ℝ := fun b => ℓ w (zTilde i (!b)) - ℓ w (zTilde i b)
      have hgZero : ∫ b : Bool, g b ∂infoGen_uniformBool = 0 := by
        rw [infoGen_uniformBool, integral_add_measure
          ((Integrable.of_finite).smul_measure (by simp))
          ((Integrable.of_finite).smul_measure (by simp)),
          integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
        simp [g]
        ring
      have hgIcc : ∀ᵐ b ∂infoGen_uniformBool, g b ∈ Set.Icc (-1 : ℝ) 1 :=
        ae_of_all _ fun b => by
          have h1 := hBound w (zTilde i (!b))
          have h2 := hBound w (zTilde i b)
          exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      have hgSub : HasSubgaussianMGF g 1 infoGen_uniformBool := by
        have hS0 := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
          (measurable_of_finite g).aemeasurable hgIcc hgZero
        convert hS0 using 1
        ext
        norm_num
      have he := measurePreserving_eval (fun _ : Fin m => infoGen_uniformBool) i
      exact HasSubgaussianMGF.of_map (X := g) (Y := Function.eval i)
        he.measurable.aemeasurable (he.map_eq.symm ▸ hgSub)
    have hSum : HasSubgaussianMGF (fun u : Fin m → Bool => ∑ i : Fin m, X i u)
        (∑ _i : Fin m, (1 : ℝ≥0)) (infoGen_uniformBoolPi m) :=
      HasSubgaussianMGF.sum_of_iIndepFun hi (s := Finset.univ)
        (c := fun _ : Fin m => (1 : ℝ≥0)) (fun i _ => hcoord i)
    have hΔEq : (fun u : Fin m → Bool => Δ_SZ (zTilde, (u, w))) =
        fun u => (m : ℝ)⁻¹ * ∑ i : Fin m, X i u := by
      funext u
      dsimp only [Δ_SZ, empRisk, infoGen_selectGhost, infoGen_selectTrain, X]
      rw [← sub_div, ← Finset.sum_sub_distrib, div_eq_inv_mul, mul_comm]
    have hSubU : HasSubgaussianMGF (fun u : Fin m → Bool => Δ_SZ (zTilde, (u, w)))
        ⟨1 / (m : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg m)⟩ (infoGen_uniformBoolPi m) := by
      refine ⟨fun t => ?_, fun t => ?_⟩
      · have hFunEq : (fun u => Real.exp ((t / (m : ℝ)) * ∑ i : Fin m, X i u)) =
            fun u => Real.exp (t * Δ_SZ (zTilde, (u, w))) := by
          funext u
          rw [show Δ_SZ (zTilde, (u, w)) = (m : ℝ)⁻¹ * ∑ i : Fin m, X i u from
            congrFun hΔEq u]
          ring_nf
        rw [← hFunEq]
        exact hSum.integrable_exp_mul (t / (m : ℝ))
      · have hRaw := hSum.mgf_le (t / (m : ℝ))
        unfold mgf at hRaw ⊢
        have hFunEq : (fun u => Real.exp ((t / (m : ℝ)) * ∑ i : Fin m, X i u)) =
            fun u => Real.exp (t * Δ_SZ (zTilde, (u, w))) := by
          funext u
          rw [show Δ_SZ (zTilde, (u, w)) = (m : ℝ)⁻¹ * ∑ i : Fin m, X i u from
            congrFun hΔEq u]
          ring_nf
        rw [hFunEq] at hRaw
        refine hRaw.trans_eq ?_
        congr 1
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          NNReal.coe_natCast, mul_one]
        change (m : ℝ) * (t / (m : ℝ)) ^ 2 / 2 = (1 / (m : ℝ)) * t ^ 2 / 2
        field_simp [hmPos.ne']
    have hMeanU : ∫ u : Fin m → Bool, Δ_SZ (zTilde, (u, w)) ∂(infoGen_uniformBoolPi m) = 0 := by
      rw [hΔEq, integral_const_mul, integral_finsetSum Finset.univ fun i _ => (hcoord i).integrable]
      have hCoordMean : ∀ i : Fin m, ∫ u : Fin m → Bool, X i u ∂(infoGen_uniformBoolPi m) = 0 := by
        intro i
        have he := measurePreserving_eval (fun _ : Fin m => infoGen_uniformBool) i
        have hEqMap : ∫ u : Fin m → Bool, X i u ∂(infoGen_uniformBoolPi m) =
            ∫ b : Bool, (ℓ w (zTilde i (!b)) - ℓ w (zTilde i b)) ∂infoGen_uniformBool := by
          have h1 := integral_map_of_stronglyMeasurable (μ := infoGen_uniformBoolPi m)
            he.measurable
            (measurable_of_finite (fun b => ℓ w (zTilde i (!b)) - ℓ w (zTilde i b))).stronglyMeasurable
          dsimp only [infoGen_uniformBoolPi] at h1
          rw [he.map_eq] at h1
          exact h1.symm
        rw [hEqMap, infoGen_uniformBool, integral_add_measure
          ((Integrable.of_finite).smul_measure (by simp))
          ((Integrable.of_finite).smul_measure (by simp)),
          integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
        simp
        ring
      simp [hCoordMean]
    exact ⟨hSubU, hMeanU⟩
  have hIntν : Integrable Δ_SZ ν := integrable_of_measurable_bounded hΔMeas hΔBdd
  have hMeanν : ∫ q, Δ_SZ q ∂ν = 0 := by
    rw [Measure.integral_compProd hIntν]
    have hInner0 : ∀ zTilde, ∫ uw, Δ_SZ (zTilde, uw) ∂(η zTilde) = 0 := by
      intro zTilde
      have hηEq : η zTilde = (infoGen_uniformBoolPi m).prod (Kernel.snd κ zTilde) := by
        dsimp only [η, infoGen_condProdKernel]
        rw [Kernel.prod_apply, Kernel.const_apply]
      rw [hηEq]
      have hIntPair : Integrable (fun uw => Δ_SZ (zTilde, uw))
          ((infoGen_uniformBoolPi m).prod (Kernel.snd κ zTilde)) :=
        integrable_of_measurable_bounded (hΔMeas.comp (measurable_const.prodMk measurable_id))
          (fun uw => hΔBdd (zTilde, uw))
      rw [integral_prod_symm _ hIntPair]
      simp [(fun w => (hCoordSubG zTilde w).2)]
    simp [hInner0]
  let σSZ : ℝ := Real.sqrt (1 / (m : ℝ))
  have hσSZ0 : 0 ≤ σSZ := Real.sqrt_nonneg _
  have hσSZSq : σSZ ^ 2 = 1 / (m : ℝ) := Real.sq_sqrt (by positivity)
  have hSubν : HasSubgaussianMGF (fun q => Δ_SZ q - ∫ r, Δ_SZ r ∂ν)
      ⟨σSZ ^ 2, sq_nonneg σSZ⟩ ν := by
    have hEqSub : (fun q => Δ_SZ q - ∫ r, Δ_SZ r ∂ν) = Δ_SZ := by
      funext q; rw [hMeanν, sub_zero]
    rw [hEqSub]
    refine ⟨fun t => ?_, fun t => ?_⟩
    · exact integrable_exp_of_measurable_bounded (measurable_const.mul hΔMeas)
        (C := |t| * 1) fun q => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hΔBdd q) (abs_nonneg t)
    · unfold mgf
      have hExpInt : Integrable (fun q => Real.exp (t * Δ_SZ q)) ν :=
        integrable_exp_of_measurable_bounded (measurable_const.mul hΔMeas)
          (C := |t| * 1) fun q => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hΔBdd q) (abs_nonneg t)
      rw [Measure.integral_compProd hExpInt]
      have hInnerLe : ∀ zTilde,
          ∫ uw, Real.exp (t * Δ_SZ (zTilde, uw)) ∂(η zTilde) ≤
            Real.exp ((⟨σSZ ^ 2, sq_nonneg σSZ⟩ : ℝ≥0) * t ^ 2 / 2) := by
        intro zTilde
        have hηEq : η zTilde = (infoGen_uniformBoolPi m).prod (Kernel.snd κ zTilde) := by
          dsimp only [η, infoGen_condProdKernel]
          rw [Kernel.prod_apply, Kernel.const_apply]
        rw [hηEq]
        have hIntPair : Integrable (fun uw => Real.exp (t * Δ_SZ (zTilde, uw)))
            ((infoGen_uniformBoolPi m).prod (Kernel.snd κ zTilde)) :=
          integrable_exp_of_measurable_bounded
            (measurable_const.mul (hΔMeas.comp (measurable_const.prodMk measurable_id)))
            (C := |t| * 1) fun uw => by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hΔBdd (zTilde, uw)) (abs_nonneg t)
        rw [integral_prod_symm _ hIntPair]
        calc ∫ w, (∫ u, Real.exp (t * Δ_SZ (zTilde, (u, w))) ∂(infoGen_uniformBoolPi m))
              ∂(Kernel.snd κ zTilde)
            ≤ ∫ _w, Real.exp ((⟨σSZ ^ 2, sq_nonneg σSZ⟩ : ℝ≥0) * t ^ 2 / 2)
                ∂(Kernel.snd κ zTilde) := by
              refine integral_mono hIntPair.integral_prod_right (integrable_const _) fun w => ?_
              have hMgf := (hCoordSubG zTilde w).1.mgf_le t
              simpa [mgf, hσSZSq] using hMgf
          _ = Real.exp ((⟨σSZ ^ 2, sq_nonneg σSZ⟩ : ℝ≥0) * t ^ 2 / 2) := by
              simp [integral_const]
      have hOuterInt :
          Integrable (fun zTilde => ∫ uw, Real.exp (t * Δ_SZ (zTilde, uw)) ∂(η zTilde))
            (infoGen_supersample D m) := by
        have hOuterMeas :
            Measurable (fun zTilde => ∫ uw, Real.exp (t * Δ_SZ (zTilde, uw)) ∂(η zTilde)) :=
          ((Real.continuous_exp.measurable.comp
            (measurable_const.mul hΔMeas)).stronglyMeasurable.integral_kernel_prod_right'
            (κ := η)).measurable
        refine integrable_of_measurable_bounded hOuterMeas (C := Real.exp (|t| * 1)) fun zTilde => ?_
        have hNN : 0 ≤ ∫ uw, Real.exp (t * Δ_SZ (zTilde, uw)) ∂(η zTilde) :=
          integral_nonneg fun _ => (Real.exp_pos _).le
        rw [abs_of_nonneg hNN]
        calc ∫ uw, Real.exp (t * Δ_SZ (zTilde, uw)) ∂(η zTilde)
            ≤ ∫ _uw, Real.exp (|t| * 1) ∂(η zTilde) := by
              refine integral_mono
                (integrable_exp_of_measurable_bounded
                  (measurable_const.mul (hΔMeas.comp (measurable_const.prodMk measurable_id)))
                  (C := |t| * 1) fun uw => by
                    rw [abs_mul]
                    exact mul_le_mul_of_nonneg_left (hΔBdd (zTilde, uw)) (abs_nonneg t))
                (integrable_const _) fun uw => Real.exp_le_exp.mpr ?_
              exact (le_abs_self _).trans (by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (hΔBdd (zTilde, uw)) (abs_nonneg t))
          _ = Real.exp (|t| * 1) := by simp [integral_const]
      calc ∫ zTilde, (∫ uw, Real.exp (t * Δ_SZ (zTilde, uw)) ∂(η zTilde))
              ∂(infoGen_supersample D m)
          ≤ ∫ _zTilde, Real.exp ((⟨σSZ ^ 2, sq_nonneg σSZ⟩ : ℝ≥0) * t ^ 2 / 2)
              ∂(infoGen_supersample D m) :=
            integral_mono hOuterInt (integrable_const _) hInnerLe
        _ = Real.exp ((⟨σSZ ^ 2, sq_nonneg σSZ⟩ : ℝ≥0) * t ^ 2 / 2) := by
            simp [integral_const]
  have hDecouple := infoGen_abs_diff_le_sqrt_kl μ ν hAC hKLNeTop Δ_SZ hIntμ hσSZ0 hSubν
  rw [hMeanν, sub_zero] at hDecouple
  have hRiskMeas : Measurable (fun w : W => risk D (ℓ w)) :=
    (hMeas.stronglyMeasurable.integral_prod_right').measurable
  have hEmpJointMeas : Measurable (fun p : (Fin m → Z) × W => empRisk p.1 (ℓ p.2)) := by
    unfold empRisk
    refine (Finset.measurable_fun_sum Finset.univ fun i _ =>
      hMeas.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))).div_const
      (m : ℝ)
  have hGapMeas : Measurable (fun p : (Fin m → Z) × W => risk D (ℓ p.2) - empRisk p.1 (ℓ p.2)) :=
    (hRiskMeas.comp measurable_snd).sub hEmpJointMeas
  have hGapBdd : ∀ p : (Fin m → Z) × W, |risk D (ℓ p.2) - empRisk p.1 (ℓ p.2)| ≤ 1 := fun p => by
    have hR : risk D (ℓ p.2) ∈ Set.Icc (0 : ℝ) 1 := by
      have hIntF := Integrable.of_mem_Icc 0 1
        (hMeas.comp (measurable_const.prodMk measurable_id)).aemeasurable (ae_of_all D (hBound p.2))
      refine ⟨integral_nonneg fun z => (hBound p.2 z).1, ?_⟩
      calc risk D (ℓ p.2) ≤ ∫ _z, (1 : ℝ) ∂D :=
            integral_mono hIntF (integrable_const (1 : ℝ)) fun z => (hBound p.2 z).2
        _ = 1 := by simp [integral_const]
    have hE : empRisk p.1 (ℓ p.2) ∈ Set.Icc (0 : ℝ) 1 := by
      unfold empRisk
      refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hBound p.2 (p.1 i)).1) hmPos.le, ?_⟩
      rw [div_le_one hmPos]
      calc ∑ i : Fin m, ℓ p.2 (p.1 i) ≤ ∑ _i : Fin m, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => (hBound p.2 (p.1 i)).2
        _ = (m : ℝ) := by simp
    exact abs_le.mpr ⟨by linarith [hR.1, hE.2], by linarith [hR.2, hE.1]⟩
  have hIntAlg : Integrable (fun p : (Fin m → Z) × W => risk D (ℓ p.2) - empRisk p.1 (ℓ p.2))
      ((draws D m) ⊗ₘ Alg) :=
    integrable_of_measurable_bounded hGapMeas hGapBdd
  have hMeanEq :
      ∫ q, Δ_SZ q ∂μ =
        ∫ p : (Fin m → Z) × W, (risk D (ℓ p.2) - empRisk p.1 (ℓ p.2)) ∂((draws D m) ⊗ₘ Alg) := by
    rw [Measure.integral_compProd hIntμ]
    have hStep1 : ∀ zTilde,
        ∫ uw, Δ_SZ (zTilde, uw) ∂(κ zTilde) =
          ∫ u : Fin m → Bool,
            (∫ w, Δ_SZ (zTilde, (u, w)) ∂(Alg (infoGen_selectTrain zTilde u)))
            ∂(infoGen_uniformBoolPi m) := by
      intro zTilde
      have hIntPair : Integrable (fun uw => Δ_SZ (zTilde, uw)) (κ zTilde) :=
        integrable_of_measurable_bounded (hΔMeas.comp (measurable_const.prodMk measurable_id))
          (fun uw => hΔBdd (zTilde, uw))
      exact ProbabilityTheory.integral_compProd hIntPair
    simp_rw [hStep1]
    let gU : (Fin m → Bool → Z) → (Fin m → Bool) → ℝ := fun zTilde u =>
      ∫ w, Δ_SZ (zTilde, (u, w)) ∂(Alg (infoGen_selectTrain zTilde u))
    have hgUInt : ∀ zTilde, Integrable (gU zTilde) (infoGen_uniformBoolPi m) := fun _ =>
      Integrable.of_finite
    have hFintype : ∀ zTilde,
        ∫ u : Fin m → Bool, gU zTilde u ∂(infoGen_uniformBoolPi m) =
          ∑ u : Fin m → Bool, ((2 : ℝ) ^ m)⁻¹ * gU zTilde u := by
      intro zTilde
      rw [integral_fintype (hgUInt zTilde)]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [measureReal_def, infoGen_uniformBoolPi_singleton u, ENNReal.toReal_pow,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow, smul_eq_mul]
    change ∫ zTilde, (∫ u : Fin m → Bool, gU zTilde u ∂(infoGen_uniformBoolPi m))
        ∂(infoGen_supersample D m) = _
    simp_rw [hFintype]
    have hgUMeas : ∀ u : Fin m → Bool, Measurable (fun zTilde => gU zTilde u) := fun u => by
      have hMeasPair : Measurable (fun p : (Fin m → Bool → Z) × W => Δ_SZ (p.1, (u, p.2))) :=
        hΔMeas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
      let hK := Alg.comap (fun zTilde => infoGen_selectTrain zTilde u)
        (infoGen_selectTrain_measurable.comp (measurable_id.prodMk measurable_const))
      exact (hMeasPair.stronglyMeasurable.integral_kernel_prod_right' (κ := hK)).measurable
    have hgUBdd : ∀ u zTilde, |gU zTilde u| ≤ 1 := fun u zTilde => by
      dsimp only [gU]
      calc |∫ w, Δ_SZ (zTilde, (u, w)) ∂(Alg (infoGen_selectTrain zTilde u))|
          ≤ ∫ w, |Δ_SZ (zTilde, (u, w))| ∂(Alg (infoGen_selectTrain zTilde u)) := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun w => Δ_SZ (zTilde, (u, w)))
        _ ≤ ∫ _w, (1 : ℝ) ∂(Alg (infoGen_selectTrain zTilde u)) :=
            integral_mono (integrable_of_measurable_bounded
              (hΔMeas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
              fun w => hΔBdd (zTilde, (u, w))).abs (integrable_const 1)
              (fun w => hΔBdd (zTilde, (u, w)))
        _ = 1 := by simp [integral_const]
    have hIntTerm : ∀ u : Fin m → Bool,
        Integrable (fun zTilde => ((2 : ℝ) ^ m)⁻¹ * gU zTilde u) (infoGen_supersample D m) :=
      fun u => (integrable_of_measurable_bounded (hgUMeas u) (hgUBdd u)).const_mul _
    rw [integral_finsetSum Finset.univ fun u _ => hIntTerm u]
    have hPerU : ∀ u : Fin m → Bool,
        ∫ zTilde, ((2 : ℝ) ^ m)⁻¹ * gU zTilde u ∂(infoGen_supersample D m) =
          ((2 : ℝ) ^ m)⁻¹ *
            ∫ p : (Fin m → Z) × W, (risk D (ℓ p.2) - empRisk p.1 (ℓ p.2))
              ∂((draws D m) ⊗ₘ Alg) := by
      intro u
      rw [integral_const_mul]
      congr 1
      let e := infoGen_trainGhostEquiv (Z := Z) u
      have hmp := infoGen_measurePreserving_train_ghost D u
      let F : (Fin m → Z) × (Fin m → Z) → ℝ := fun p =>
        ∫ w, (empRisk p.2 (ℓ w) - empRisk p.1 (ℓ w)) ∂(Alg p.1)
      have hFEq : (fun zTilde => gU zTilde u) = fun zTilde => F (e zTilde) := rfl
      rw [hFEq, hmp.integral_comp' F]
      have hFMeas : Measurable F := by
        have hEmp2Meas : Measurable (fun q : ((Fin m → Z) × (Fin m → Z)) × W =>
            empRisk q.1.2 (ℓ q.2) - empRisk q.1.1 (ℓ q.2)) := by
          have hA : Measurable (fun q : ((Fin m → Z) × (Fin m → Z)) × W => empRisk q.1.2 (ℓ q.2)) := by
            unfold empRisk
            refine (Finset.measurable_fun_sum Finset.univ fun i _ =>
              hMeas.comp (measurable_snd.prodMk
                ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)))).div_const
              (m : ℝ)
          have hB : Measurable (fun q : ((Fin m → Z) × (Fin m → Z)) × W => empRisk q.1.1 (ℓ q.2)) := by
            unfold empRisk
            refine (Finset.measurable_fun_sum Finset.univ fun i _ =>
              hMeas.comp (measurable_snd.prodMk
                ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)))).div_const
              (m : ℝ)
          exact hA.sub hB
        exact (hEmp2Meas.stronglyMeasurable.integral_kernel_prod_right'
          (κ := Alg.comap Prod.fst measurable_fst)).measurable
      have hEmpIcc : ∀ (s : Fin m → Z) (w : W), empRisk s (ℓ w) ∈ Set.Icc (0 : ℝ) 1 := fun s w => by
        unfold empRisk
        refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hBound _ _).1) hmPos.le, ?_⟩
        rw [div_le_one hmPos]
        calc ∑ i : Fin m, ℓ w (s i) ≤ ∑ _i : Fin m, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => (hBound _ _).2
          _ = (m : ℝ) := by simp
      have hFBdd : ∀ p, |F p| ≤ 1 := fun p => by
        dsimp only [F]
        calc |∫ w, (empRisk p.2 (ℓ w) - empRisk p.1 (ℓ w)) ∂(Alg p.1)|
            ≤ ∫ w, |empRisk p.2 (ℓ w) - empRisk p.1 (ℓ w)| ∂(Alg p.1) := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun w => empRisk p.2 (ℓ w) - empRisk p.1 (ℓ w))
          _ ≤ ∫ _w, (1 : ℝ) ∂(Alg p.1) := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                (integrable_const _) (ae_of_all _ fun w => ?_)
              have hE1 := hEmpIcc p.2 w
              have hE2 := hEmpIcc p.1 w
              exact abs_le.mpr ⟨by linarith [hE1.1, hE2.2], by linarith [hE1.2, hE2.1]⟩
          _ = 1 := by simp
      have hFInt : Integrable F ((draws D m).prod (draws D m)) :=
        integrable_of_measurable_bounded hFMeas hFBdd
      rw [integral_prod F hFInt]
      have hInner : ∀ sTrain : Fin m → Z,
          ∫ sGhost : Fin m → Z, F (sTrain, sGhost) ∂(draws D m) =
            ∫ w : W, (risk D (ℓ w) - empRisk sTrain (ℓ w)) ∂(Alg sTrain) := by
        intro sTrain
        let H : (Fin m → Z) × W → ℝ := fun sw => empRisk sw.1 (ℓ sw.2) - empRisk sTrain (ℓ sw.2)
        have hHMeas : Measurable H := by
          have hA : Measurable (fun sw : (Fin m → Z) × W => empRisk sw.1 (ℓ sw.2)) :=
            (Finset.measurable_fun_sum Finset.univ fun i _ =>
              hMeas.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))).div_const
              (m : ℝ)
          have hB : Measurable (fun sw : (Fin m → Z) × W => empRisk sTrain (ℓ sw.2)) :=
            (Finset.measurable_fun_sum Finset.univ fun i _ =>
              hMeas.comp (measurable_snd.prodMk measurable_const)).div_const (m : ℝ)
          exact hA.sub hB
        have hHBdd : ∀ sw, |H sw| ≤ 1 := fun sw => by
          have hE1 : empRisk sw.1 (ℓ sw.2) ∈ Set.Icc (0 : ℝ) 1 := by
            unfold empRisk
            refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hBound _ _).1) hmPos.le, ?_⟩
            rw [div_le_one hmPos]
            calc ∑ i : Fin m, ℓ sw.2 (sw.1 i) ≤ ∑ _i : Fin m, (1 : ℝ) :=
                  Finset.sum_le_sum fun i _ => (hBound _ _).2
              _ = (m : ℝ) := by simp
          have hE2 : empRisk sTrain (ℓ sw.2) ∈ Set.Icc (0 : ℝ) 1 := by
            unfold empRisk
            refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hBound _ _).1) hmPos.le, ?_⟩
            rw [div_le_one hmPos]
            calc ∑ i : Fin m, ℓ sw.2 (sTrain i) ≤ ∑ _i : Fin m, (1 : ℝ) :=
                  Finset.sum_le_sum fun i _ => (hBound _ _).2
              _ = (m : ℝ) := by simp
          exact abs_le.mpr ⟨by linarith [hE1.1, hE2.2], by linarith [hE1.2, hE2.1]⟩
        have hHInt : Integrable H ((draws D m).prod (Alg sTrain)) :=
          integrable_of_measurable_bounded hHMeas hHBdd
        have hSwap :
            ∫ sGhost : Fin m → Z, (∫ w : W, H (sGhost, w) ∂(Alg sTrain)) ∂(draws D m) =
              ∫ w : W, (∫ sGhost : Fin m → Z, H (sGhost, w) ∂(draws D m)) ∂(Alg sTrain) :=
          (integral_prod H hHInt).symm.trans (integral_prod_symm H hHInt)
        change ∫ sGhost : Fin m → Z, (∫ w : W, H (sGhost, w) ∂(Alg sTrain)) ∂(draws D m) = _
        rw [hSwap]
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        have hEmpRiskMean : ∫ sGhost : Fin m → Z, empRisk sGhost (ℓ w) ∂(draws D m) =
            risk D (ℓ w) := by
          have hWSub := infoGen_empRisk_sub_risk_subgaussian D hm (ℓ w)
            (hMeas.comp (measurable_const.prodMk measurable_id)) (σ := 1 / 2) (by
              have hEqC : (⟨(1 / 2 : ℝ) ^ 2, sq_nonneg (1 / 2 : ℝ)⟩ : ℝ≥0) = (1 / 4 : ℝ≥0) := by
                ext
                push_cast
                norm_num
              rw [hEqC]
              exact centered_loss_subgaussian D (ℓ w)
                (hMeas.comp (measurable_const.prodMk measurable_id)) (hBound w))
          have hZero := hWSub.2
          have hIntEmp : Integrable (fun sGhost => empRisk sGhost (ℓ w)) (draws D m) :=
            integrable_of_measurable_bounded
              ((Finset.measurable_fun_sum Finset.univ fun i _ =>
                (hMeas.comp (measurable_const.prodMk measurable_id)).comp
                  (measurable_pi_apply i)).div_const (m : ℝ))
              (C := 1) fun sGhost => by
                have hE : empRisk sGhost (ℓ w) ∈ Set.Icc (0 : ℝ) 1 := by
                  unfold empRisk
                  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hBound _ _).1) hmPos.le, ?_⟩
                  rw [div_le_one hmPos]
                  calc ∑ i : Fin m, ℓ w (sGhost i) ≤ ∑ _i : Fin m, (1 : ℝ) :=
                        Finset.sum_le_sum fun i _ => (hBound _ _).2
                    _ = (m : ℝ) := by simp
                exact abs_le.mpr ⟨by linarith [hE.1], hE.2⟩
          rw [integral_sub (integrable_const _) hIntEmp, integral_const] at hZero
          simp only [probReal_univ, smul_eq_mul, one_mul] at hZero
          linarith
        have hIntE : Integrable (fun sGhost => empRisk sGhost (ℓ w)) (draws D m) :=
          integrable_of_measurable_bounded
            ((Finset.measurable_fun_sum Finset.univ fun i _ =>
              (hMeas.comp (measurable_const.prodMk measurable_id)).comp
                (measurable_pi_apply i)).div_const (m : ℝ))
            (C := 1) fun sGhost => by
              have hE : empRisk sGhost (ℓ w) ∈ Set.Icc (0 : ℝ) 1 := by
                unfold empRisk
                refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hBound _ _).1) hmPos.le, ?_⟩
                rw [div_le_one hmPos]
                calc ∑ i : Fin m, ℓ w (sGhost i) ≤ ∑ _i : Fin m, (1 : ℝ) :=
                      Finset.sum_le_sum fun i _ => (hBound _ _).2
                  _ = (m : ℝ) := by simp
              exact abs_le.mpr ⟨by linarith [hE.1], hE.2⟩
        dsimp only [H]
        rw [integral_sub hIntE (integrable_const _), hEmpRiskMean, integral_const]
        simp
      simp_rw [hInner]
      exact (Measure.integral_compProd hIntAlg).symm
    simp_rw [hPerU]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul, ← mul_assoc]
    have hPowNe : ((2 : ℝ) ^ m) ≠ 0 := by positivity
    simp [hPowNe]
  rw [← hMeanEq]
  refine ⟨hDecouple.trans_eq ?_, hCMIBound.1⟩
  congr 1
  change 2 * σSZ ^ 2 * (klDiv μ ν).toReal = 2 / (m : ℝ) * (infoGen_cmi Alg D).toReal
  dsimp only [μ, ν, κ, η, infoGen_cmi]
  rw [hσSZSq]
  ring

/-! ## 4. Deterministic Injective Learner MI vs. CMI Separation Wall -/

/-- Witness packaging the separation between raw MI (`⊤`) and Steinke–Zakynthinou CMI (`≤ log 2`). -/
structure infoGen_MICMISeparationWitness : Prop where
  raw_mi_infinite :
    let D : Measure ℝ := gaussianReal 0 1
    let Alg : Kernel (Fin 1 → ℝ) ℝ := Kernel.deterministic (fun s : Fin 1 → ℝ => s 0)
      (measurable_pi_apply 0)
    infoGen_mutualInfo ((draws D 1) ⊗ₘ Alg) = ⊤
  cmi_finite :
    let D : Measure ℝ := gaussianReal 0 1
    let Alg : Kernel (Fin 1 → ℝ) ℝ := Kernel.deterministic (fun s : Fin 1 → ℝ => s 0)
      (measurable_pi_apply 0)
    infoGen_cmi Alg D ≠ ⊤
  cmi_le_log_two :
    let D : Measure ℝ := gaussianReal 0 1
    let Alg : Kernel (Fin 1 → ℝ) ℝ := Kernel.deterministic (fun s : Fin 1 → ℝ => s 0)
      (measurable_pi_apply 0)
    (infoGen_cmi Alg D).toReal ≤ Real.log 2
  cmi_gen_bound :
    let D : Measure ℝ := gaussianReal 0 1
    let Alg : Kernel (Fin 1 → ℝ) ℝ := Kernel.deterministic (fun s : Fin 1 → ℝ => s 0)
      (measurable_pi_apply 0)
    let P_SW : Measure ((Fin 1 → ℝ) × ℝ) := (draws D 1) ⊗ₘ Alg
    ∀ (ℓ : ℝ → ℝ → ℝ), Measurable (Function.uncurry ℓ) →
      (∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1) →
      |∫ p : (Fin 1 → ℝ) × ℝ, (risk D (ℓ p.2) - empRisk p.1 (ℓ p.2)) ∂P_SW| ≤
        Real.sqrt (2 * Real.log 2)

/-- **Deterministic Injective Learner MI vs. CMI Wall (`infoGen_deterministic_mi_infinite_cmi_finite_wall`):**
For `m = 1`, `D = gaussianReal 0 1`, and the deterministic memorizing learner
`Alg = Kernel.deterministic (fun s : Fin 1 → ℝ => s 0) ...`:
- Raw mutual information explodes (`infoGen_mutualInfo ((draws D 1) ⊗ₘ Alg) = ⊤`).
- Steinke–Zakynthinou CMI stays strictly finite and bounded (`infoGen_cmi Alg D ≠ ⊤`,
  `(infoGen_cmi Alg D).toReal ≤ Real.log 2`), and for any `[0, 1]`-valued loss yields the
  finite generalization bound `≤ Real.sqrt (2 * Real.log 2)`. -/
theorem infoGen_deterministic_mi_infinite_cmi_finite_wall : infoGen_MICMISeparationWitness := by
  let D : Measure ℝ := gaussianReal 0 1
  let Alg : Kernel (Fin 1 → ℝ) ℝ := Kernel.deterministic (fun s : Fin 1 → ℝ => s 0)
    (measurable_pi_apply 0)
  let P_SW : Measure ((Fin 1 → ℝ) × ℝ) := (draws D 1) ⊗ₘ Alg
  haveI : IsProbabilityMeasure D := by dsimp only [D]; infer_instance
  haveI : IsProbabilityMeasure (draws D 1) := by unfold draws; infer_instance
  haveI : IsProbabilityMeasure P_SW := by dsimp only [P_SW]; infer_instance
  let diag : Set ((Fin 1 → ℝ) × ℝ) := {p | p.2 = p.1 0}
  have hDiagMeas : MeasurableSet diag := by
    have hPre : (fun p : (Fin 1 → ℝ) × ℝ => p.2 - p.1 0) ⁻¹' {0} = diag := by
      ext p
      simp [diag, sub_eq_zero]
    rw [← hPre]
    exact (MeasurableSet.singleton (0 : ℝ)).preimage
      (measurable_snd.sub ((measurable_pi_apply 0).comp measurable_fst))
  have hPSWDiag : P_SW diag = 1 := by
    dsimp only [P_SW]
    rw [Measure.compProd_apply hDiagMeas]
    have hEach : ∀ s : Fin 1 → ℝ, Alg s (Prod.mk s ⁻¹' diag) = 1 := fun s => by
      dsimp only [Alg]
      rw [Kernel.deterministic_apply' (measurable_pi_apply 0) s
        (hDiagMeas.preimage measurable_prodMk_left)]
      have hMem : s 0 ∈ Prod.mk s ⁻¹' diag := rfl
      simp [hMem]
    simp_rw [hEach]
    simp
  have hSndEq : P_SW.snd = D := by
    dsimp only [P_SW]
    rw [Measure.snd_compProd,
      Measure.deterministic_comp_eq_map (μ := draws D 1) (measurable_pi_apply 0)]
    exact (measurePreserving_eval (fun _ : Fin 1 => D) 0).map_eq
  have hNoAtoms : NoAtoms D := noAtoms_gaussianReal one_ne_zero
  have hProdDiag : (P_SW.fst.prod P_SW.snd) diag = 0 := by
    rw [Measure.prod_apply hDiagMeas, hSndEq]
    have hEach : ∀ s : Fin 1 → ℝ, D (Prod.mk s ⁻¹' diag) = 0 := fun s => by
      have hPre : Prod.mk s ⁻¹' diag = {s 0} := by
        ext x
        simp [diag]
      rw [hPre]
      exact measure_singleton (s 0)
    simp_rw [hEach]
    simp
  have hNotAC : ¬ (P_SW ≪ P_SW.fst.prod P_SW.snd) := by
    intro hAC
    have hZero := hAC hProdDiag
    rw [hPSWDiag] at hZero
    exact one_ne_zero hZero
  have hMITop : infoGen_mutualInfo P_SW = ⊤ := by
    unfold infoGen_mutualInfo
    exact klDiv_of_not_ac hNotAC
  have hCMI := infoGen_cmi_le_m_log_two Alg D
  simp only [Nat.cast_one, one_mul] at hCMI
  refine ⟨hMITop, hCMI.2.1, hCMI.2.2, fun ℓ hMeas hBound => ?_⟩
  have hSZ := (infoGen_steinke_zakynthinou_cmi_bound (m := 1) le_rfl D Alg ℓ hMeas hBound).1
  simp only [Nat.cast_one, div_one] at hSZ
  exact hSZ.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hCMI.2.2 (by norm_num)))

end StatisticalLearningBounds.InformationTheoreticCMI
