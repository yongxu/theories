import OpenFrontier.NonMarkovRobustnessTheory

/-!
# Correlated-Shock Non-Stationary SGD Tracking & Rule-2 Humility (`OpenFrontier.NonMarkovRobustnessWitnesses`)

Split leaf for `OpenFrontier.NonMarkovRobustness`.
-/

namespace OpenFrontier.NonMarkovRobustness

open scoped BigOperators
open Classical

/-! ## Part 4: Correlated-Shock Non-Stationary SGD Tracking Radius & Margin-Breach Wall -/

/-- Weighted Cauchy–Schwarz bound for finite-support Euclidean random vectors. -/
theorem weighted_eucDot_le_sqrt_mul_sqrt {d : ℕ} {Ξ : Type} [Fintype Ξ]
    (ν : ObservationalFidelity.FinDist Ξ) (a b : Ξ → (Fin d → ℝ)) :
    ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucDot (a ξ) (b ξ) ≤
      Real.sqrt (∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (a ξ)) *
        Real.sqrt (∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (b ξ)) := by
  set Ea : ℝ := ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (a ξ)
  set Eb : ℝ := ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (b ξ)
  have hEa_nn : 0 ≤ Ea := Finset.sum_nonneg fun ξ _ =>
    mul_nonneg (ν.nonneg ξ) (ConstructiveSynthesis.SGDTracking.eucSqNorm_nonneg (a ξ))
  have hEb_nn : 0 ≤ Eb := Finset.sum_nonneg fun ξ _ =>
    mul_nonneg (ν.nonneg ξ) (ConstructiveSynthesis.SGDTracking.eucSqNorm_nonneg (b ξ))
  set A : ℝ := Real.sqrt Ea
  set B : ℝ := Real.sqrt Eb
  have hA_sq : A ^ 2 = Ea := Real.sq_sqrt hEa_nn
  have hB_sq : B ^ 2 = Eb := Real.sq_sqrt hEb_nn
  rcases eq_or_lt_of_le (Real.sqrt_nonneg Ea) with hA0 | hApos
  · have hEa0 : Ea = 0 := by nlinarith [hA_sq, hA0]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun ξ _ =>
      mul_nonneg (ν.nonneg ξ) (ConstructiveSynthesis.SGDTracking.eucSqNorm_nonneg (a ξ))).mp hEa0
    have hsum0 : ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucDot (a ξ) (b ξ) = 0 := by
      refine Finset.sum_eq_zero fun ξ hξ => ?_
      have hz := hall ξ hξ
      rcases mul_eq_zero.mp hz with hw | hsq
      · rw [hw, zero_mul]
      · have ha0 : a ξ = 0 :=
          (ConstructiveSynthesis.SGDTracking.eucSqNorm_eq_zero_iff (a ξ)).mp hsq
        rw [ha0, ConstructiveSynthesis.SGDTracking.eucDot_zero_left, mul_zero]
    rw [hsum0]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · rcases eq_or_lt_of_le (Real.sqrt_nonneg Eb) with hB0 | hBpos
    · have hEb0 : Eb = 0 := by nlinarith [hB_sq, hB0]
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun ξ _ =>
        mul_nonneg (ν.nonneg ξ) (ConstructiveSynthesis.SGDTracking.eucSqNorm_nonneg (b ξ))).mp hEb0
      have hsum0 : ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucDot (a ξ) (b ξ) = 0 := by
        refine Finset.sum_eq_zero fun ξ hξ => ?_
        have hz := hall ξ hξ
        rcases mul_eq_zero.mp hz with hw | hsq
        · rw [hw, zero_mul]
        · have hb0 : b ξ = 0 :=
            (ConstructiveSynthesis.SGDTracking.eucSqNorm_eq_zero_iff (b ξ)).mp hsq
          rw [hb0, ConstructiveSynthesis.SGDTracking.eucDot_zero_right, mul_zero]
      rw [hsum0]
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · have hcomb_nn :
          0 ≤ ∑ ξ : Ξ, ν.w ξ *
            ConstructiveSynthesis.SGDTracking.eucSqNorm (B • a ξ - A • b ξ) :=
        Finset.sum_nonneg fun ξ _ =>
          mul_nonneg (ν.nonneg ξ) (ConstructiveSynthesis.SGDTracking.eucSqNorm_nonneg _)
      have hexpand : ∀ ξ : Ξ,
          ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (B • a ξ - A • b ξ) =
          B ^ 2 * (ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (a ξ)) -
            2 * A * B * (ν.w ξ * ConstructiveSynthesis.SGDTracking.eucDot (a ξ) (b ξ)) +
            A ^ 2 * (ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (b ξ)) := by
        intro ξ
        rw [ConstructiveSynthesis.SGDTracking.eucSqNorm_sub,
          ConstructiveSynthesis.SGDTracking.eucSqNorm_smul,
          ConstructiveSynthesis.SGDTracking.eucSqNorm_smul,
          ConstructiveSynthesis.SGDTracking.eucDot_smul_left,
          ConstructiveSynthesis.SGDTracking.eucDot_smul_right]
        ring
      rw [Finset.sum_congr rfl fun ξ _ => hexpand ξ, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hcomb_nn
      have hABpos : 0 < 2 * A * B := by positivity
      have hineq :
          2 * A * B * ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucDot (a ξ) (b ξ) ≤
            2 * A * B * (A * B) := by
        nlinarith [hA_sq, hB_sq]
      exact le_of_mul_le_mul_left hineq hABpos

/-- **One-Step Correlated-Shock RMS Tracking Recursion:**
When the gradient update has zero-mean finite-support noise `gradNoise` (`variance ≤ σ_grad²`)
and the target shifts by `corrDrift + shockNoise ξ` with `‖corrDrift‖₂ ≤ ρ_corr * ‖w - wStar‖₂ + δ₀`
and zero-mean `shockNoise` (`variance ≤ σ_shock²`), exact cross-term cancellation via
`ConstructiveSynthesis.SGDTracking.expected_sq_norm_zero_mean_noise` yields the RMS bound
`√(E[‖nextErr‖₂²]) ≤ (contractRate μ L η + ρ_corr) * ‖w - wStar‖₂ + (δ₀ + η * σ_grad + σ_shock)`. -/
theorem correlated_shock_rms_step {d : ℕ} {Ξ : Type} [Fintype Ξ]
    {μ L η ρ_corr δ₀ σ_grad σ_shock : ℝ}
    (hμL : μ ≤ L) (hη : 0 ≤ η) (hσg : 0 ≤ σ_grad) (hσs : 0 ≤ σ_shock)
    {grad : (Fin d → ℝ) → (Fin d → ℝ)} {w wStar corrDrift : Fin d → ℝ}
    (hcoco : ConstructiveSynthesis.SGDTracking.IsMuLCocoercive μ L grad wStar)
    (ν : ObservationalFidelity.FinDist Ξ) (gradNoise shockNoise : Ξ → (Fin d → ℝ))
    (hmeanG : ∑ ξ : Ξ, ν.w ξ • gradNoise ξ = 0)
    (hmeanS : ∑ ξ : Ξ, ν.w ξ • shockNoise ξ = 0)
    (hvarG : ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (gradNoise ξ) ≤ σ_grad ^ 2)
    (hvarS : ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (shockNoise ξ) ≤ σ_shock ^ 2)
    (hcorr : ConstructiveSynthesis.SGDTracking.eucNorm corrDrift ≤
      ρ_corr * ConstructiveSynthesis.SGDTracking.eucNorm (w - wStar) + δ₀) :
    Real.sqrt (∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm
        (ConstructiveSynthesis.SGDTracking.noisyGradStep grad η w (gradNoise ξ) -
          (wStar + corrDrift + shockNoise ξ))) ≤
      (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) *
        ConstructiveSynthesis.SGDTracking.eucNorm (w - wStar) + (δ₀ + η * σ_grad + σ_shock) := by
  let detErr : Fin d → ℝ := (w - η • grad w) - wStar
  let combNoise : Ξ → (Fin d → ℝ) := fun ξ => η • gradNoise ξ + shockNoise ξ
  have hrew : ∀ ξ : Ξ,
      ConstructiveSynthesis.SGDTracking.noisyGradStep grad η w (gradNoise ξ) -
          (wStar + corrDrift + shockNoise ξ) =
        (detErr - corrDrift) - (1 : ℝ) • combNoise ξ := by
    intro ξ
    funext i
    simp only [ConstructiveSynthesis.SGDTracking.noisyGradStep, detErr, combNoise,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    ring
  have hmeanC : ∑ ξ : Ξ, ν.w ξ • combNoise ξ = 0 := by
    simp only [combNoise, smul_add, Finset.sum_add_distrib]
    have hsmul : ∑ ξ : Ξ, ν.w ξ • (η • gradNoise ξ) = η • ∑ ξ : Ξ, ν.w ξ • gradNoise ξ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun ξ _ => smul_comm (ν.w ξ) η (gradNoise ξ)
    rw [hsmul, hmeanG, smul_zero, hmeanS, add_zero]
  have hpyth :
      ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm
          (ConstructiveSynthesis.SGDTracking.noisyGradStep grad η w (gradNoise ξ) -
            (wStar + corrDrift + shockNoise ξ)) =
        ConstructiveSynthesis.SGDTracking.eucSqNorm (detErr - corrDrift) +
          ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (combNoise ξ) := by
    have hcongr :
        ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm
            (ConstructiveSynthesis.SGDTracking.noisyGradStep grad η w (gradNoise ξ) -
              (wStar + corrDrift + shockNoise ξ)) =
          ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm
            ((detErr - corrDrift) - (1 : ℝ) • combNoise ξ) :=
      Finset.sum_congr rfl fun ξ _ => by rw [hrew ξ]
    rw [hcongr]
    have hpy := ConstructiveSynthesis.SGDTracking.expected_sq_norm_zero_mean_noise
      ν combNoise hmeanC (detErr - corrDrift) 1
    simpa only [one_pow, one_mul] using hpy
  have hvarC :
      ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (combNoise ξ) ≤
        (η * σ_grad + σ_shock) ^ 2 := by
    have hexp : ∀ ξ : Ξ,
        ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (combNoise ξ) =
          η ^ 2 * (ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (gradNoise ξ)) +
            2 * η * (ν.w ξ * ConstructiveSynthesis.SGDTracking.eucDot (gradNoise ξ) (shockNoise ξ)) +
            ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (shockNoise ξ) := by
      intro ξ
      simp only [combNoise]
      rw [ConstructiveSynthesis.SGDTracking.eucSqNorm_add,
        ConstructiveSynthesis.SGDTracking.eucSqNorm_smul,
        ConstructiveSynthesis.SGDTracking.eucDot_smul_left]
      ring
    rw [Finset.sum_congr rfl fun ξ _ => hexp ξ, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    have hcs := weighted_eucDot_le_sqrt_mul_sqrt ν gradNoise shockNoise
    have hsqrtG :
        Real.sqrt (∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (gradNoise ξ)) ≤
          σ_grad := by
      have hs := Real.sqrt_le_sqrt hvarG
      rwa [Real.sqrt_sq hσg] at hs
    have hsqrtS :
        Real.sqrt (∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (shockNoise ξ)) ≤
          σ_shock := by
      have hs := Real.sqrt_le_sqrt hvarS
      rwa [Real.sqrt_sq hσs] at hs
    have hcross :
        ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucDot (gradNoise ξ) (shockNoise ξ) ≤
          σ_grad * σ_shock :=
      le_trans hcs (mul_le_mul hsqrtG hsqrtS (Real.sqrt_nonneg _) hσg)
    have h2η : 0 ≤ 2 * η := by linarith
    have hterm1 :
        η ^ 2 * ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (gradNoise ξ) ≤
          η ^ 2 * σ_grad ^ 2 :=
      mul_le_mul_of_nonneg_left hvarG (sq_nonneg η)
    have hterm2 :
        2 * η * ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucDot (gradNoise ξ) (shockNoise ξ) ≤
          2 * η * (σ_grad * σ_shock) :=
      mul_le_mul_of_nonneg_left hcross h2η
    nlinarith
  have hdet_norm :
      ConstructiveSynthesis.SGDTracking.eucNorm (detErr - corrDrift) ≤
        (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) *
          ConstructiveSynthesis.SGDTracking.eucNorm (w - wStar) + δ₀ := by
    have htri := ConstructiveSynthesis.SGDTracking.eucNorm_sub_le detErr corrDrift
    have hdet := ConstructiveSynthesis.SGDTracking.cocoercive_implies_grad_step_contraction
      (η := η) hμL hcoco w
    linarith
  have hdet_nn :
      0 ≤ (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) *
        ConstructiveSynthesis.SGDTracking.eucNorm (w - wStar) + δ₀ :=
    le_trans (ConstructiveSynthesis.SGDTracking.eucNorm_nonneg _) hdet_norm
  have hdet_sq :
      ConstructiveSynthesis.SGDTracking.eucSqNorm (detErr - corrDrift) ≤
        ((ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) *
          ConstructiveSynthesis.SGDTracking.eucNorm (w - wStar) + δ₀) ^ 2 := by
    have hsq := pow_le_pow_left₀ (ConstructiveSynthesis.SGDTracking.eucNorm_nonneg _) hdet_norm 2
    rwa [ConstructiveSynthesis.SGDTracking.eucNorm_sq] at hsq
  have hrhs_nn :
      0 ≤ (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) *
        ConstructiveSynthesis.SGDTracking.eucNorm (w - wStar) + (δ₀ + η * σ_grad + σ_shock) := by
    have hns : 0 ≤ η * σ_grad + σ_shock := add_nonneg (mul_nonneg hη hσg) hσs
    linarith
  have hnoise_nn : 0 ≤ η * σ_grad + σ_shock := add_nonneg (mul_nonneg hη hσg) hσs
  have hsum_sq :
      ConstructiveSynthesis.SGDTracking.eucSqNorm (detErr - corrDrift) +
          ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (combNoise ξ) ≤
        ((ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) *
          ConstructiveSynthesis.SGDTracking.eucNorm (w - wStar) + (δ₀ + η * σ_grad + σ_shock)) ^ 2 := by
    have hcross_ab :
        0 ≤ ((ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) *
            ConstructiveSynthesis.SGDTracking.eucNorm (w - wStar) + δ₀) *
          (η * σ_grad + σ_shock) :=
      mul_nonneg hdet_nn hnoise_nn
    nlinarith
  rw [hpyth]
  have hsqrt := Real.sqrt_le_sqrt hsum_sq
  rwa [Real.sqrt_sq hrhs_nn] at hsqrt

/-- Coupled `(w, wStar)` iteration under 1D `κ`-quadratic gradient and correlated target drift
`ρ_corr` aligned against contraction. -/
noncomputable def corrIterPair (κ η sgn ρ_corr : ℝ)
    (s₀ : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : ℕ → (Fin 1 → ℝ) × (Fin 1 → ℝ)
  | 0 => s₀
  | t + 1 =>
      let prev := corrIterPair κ η sgn ρ_corr s₀ t
      (prev.1 - η • ConstructiveSynthesis.SGDTracking.quad1DGrad κ prev.2 prev.1,
        prev.2 + ((-sgn * ρ_corr) • (prev.1 - prev.2)))

theorem corrIterPair_sub (κ η sgn ρ_corr : ℝ) (hsgn : 1 - η * κ = sgn * |1 - η * κ|)
    (s₀ : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    ∀ t : ℕ,
      (corrIterPair κ η sgn ρ_corr s₀ t).1 - (corrIterPair κ η sgn ρ_corr s₀ t).2 =
        (sgn * (|1 - η * κ| + ρ_corr)) ^ t • (s₀.1 - s₀.2)
  | 0 => by
      simp [corrIterPair]
  | t + 1 => by
      have hih := corrIterPair_sub κ η sgn ρ_corr hsgn s₀ t
      funext i
      have hi := congrFun hih i
      simp only [corrIterPair, ConstructiveSynthesis.SGDTracking.quad1DGrad,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      rw [pow_succ]
      have halg :
          ((corrIterPair κ η sgn ρ_corr s₀ t).1 i -
              η * (κ * ((corrIterPair κ η sgn ρ_corr s₀ t).1 i -
                (corrIterPair κ η sgn ρ_corr s₀ t).2 i))) -
            ((corrIterPair κ η sgn ρ_corr s₀ t).2 i +
              (-sgn * ρ_corr) * ((corrIterPair κ η sgn ρ_corr s₀ t).1 i -
                (corrIterPair κ η sgn ρ_corr s₀ t).2 i)) =
          ((1 - η * κ) + sgn * ρ_corr) *
            ((corrIterPair κ η sgn ρ_corr s₀ t).1 i -
              (corrIterPair κ η sgn ρ_corr s₀ t).2 i) := by
        ring
      rw [halg, hi]
      have h1 : (1 - η * κ) + sgn * ρ_corr = sgn * (|1 - η * κ| + ρ_corr) := by
        linear_combination hsgn
      rw [h1]
      ring

/-- **5. Correlated-Shock SGD Tracking Radius & Margin-Breach Divergence Wall:**
Directly joining `ConstructiveSynthesis.SGDTracking`:
1. **Tracking Regime (`contractRate μ L η + ρ_corr < 1`):** Under `IsMuLCocoercive μ L grad wStar`,
   correlated target drift `‖corrDrift‖₂ ≤ ρ_corr * ‖w - wStar‖₂ + δ₀`, and zero-mean finite-support
   gradient/shock noises with RMS ceilings `(σ_grad, σ_shock)`, the next-step RMS tracking error
   obeys `≤ q_eff * ‖w - wStar‖₂ + (δ₀ + η * σ_grad + σ_shock)` where `q_eff = contractRate μ L η + ρ_corr`,
   and every radius `R ≥ (δ₀ + η * σ_grad + σ_shock) / (1 - q_eff)` is one-step RMS invariant.
2. **Margin-Breach Divergence Wall (`1 < contractRate μ L η + ρ_corr`):** Even within the
   un-correlated stability interval `0 < η < 2 / L`, once correlation + step size breach the
   cocoercivity contraction margin (`1 < contractRate μ L η + ρ_corr`), there exists an explicit
   `IsMuLCocoercive μ L` family (`quad1DGrad κ`) with target shift `‖wStar_{t+1} - wStar_t‖₂ = ρ_corr * ‖w_t - wStar_t‖₂`
   whose error grows geometrically as `(contractRate μ L η + ρ_corr) ^ t * ‖w₀ - wStar₀‖₂` and
   diverges strictly past every finite radius `R : ℝ` whenever `w₀ ≠ wStar₀`.
3. **1-Step Viability Escape Wall (`R < q_eff * R + η * b_noise + δ₀`):** Whenever the tracking
   ball inequality fails, `ConstructiveSynthesis.SGDTracking.drift_exceeds_tracking_ball_wall`
   produces a 1-step escape falsifying `Becoming.Viability.Kernel` for `trackingGuard R`. -/
theorem correlated_shock_sgd_tracking_radius {μ L η ρ_corr : ℝ}
    (hμL : μ ≤ L) (hη : 0 ≤ η) (hρ : 0 ≤ ρ_corr) :
    (∀ {d : ℕ} {Ξ : Type} [Fintype Ξ] {δ₀ σ_grad σ_shock R : ℝ}
      (_hδ : 0 ≤ δ₀) (_hσg : 0 ≤ σ_grad) (_hσs : 0 ≤ σ_shock)
      (grad : (Fin d → ℝ) → (Fin d → ℝ)) (w wStar corrDrift : Fin d → ℝ),
      ConstructiveSynthesis.SGDTracking.IsMuLCocoercive μ L grad wStar →
      ∀ (ν : ObservationalFidelity.FinDist Ξ) (gradNoise shockNoise : Ξ → (Fin d → ℝ)),
      ∑ ξ : Ξ, ν.w ξ • gradNoise ξ = 0 →
      ∑ ξ : Ξ, ν.w ξ • shockNoise ξ = 0 →
      ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (gradNoise ξ) ≤ σ_grad ^ 2 →
      ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (shockNoise ξ) ≤ σ_shock ^ 2 →
      ConstructiveSynthesis.SGDTracking.eucNorm corrDrift ≤
        ρ_corr * ConstructiveSynthesis.SGDTracking.eucNorm (w - wStar) + δ₀ →
      ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr < 1 →
      (δ₀ + η * σ_grad + σ_shock) /
          (1 - (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr)) ≤ R →
      ConstructiveSynthesis.SGDTracking.eucNorm (w - wStar) ≤ R →
      Real.sqrt (∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm
          (ConstructiveSynthesis.SGDTracking.noisyGradStep grad η w (gradNoise ξ) -
            (wStar + corrDrift + shockNoise ξ))) ≤ R) ∧
    (1 < ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr →
      ∀ (w₀ wStar₀ : Fin 1 → ℝ), w₀ ≠ wStar₀ →
      ∃ (κ sgn : ℝ),
        (∀ wStar : Fin 1 → ℝ,
          ConstructiveSynthesis.SGDTracking.IsMuLCocoercive μ L
            (ConstructiveSynthesis.SGDTracking.quad1DGrad κ wStar) wStar) ∧
        (∀ t : ℕ,
          let st := corrIterPair κ η sgn ρ_corr (w₀, wStar₀) t
          let stNext := corrIterPair κ η sgn ρ_corr (w₀, wStar₀) (t + 1)
          ConstructiveSynthesis.SGDTracking.eucNorm (stNext.2 - st.2) =
            ρ_corr * ConstructiveSynthesis.SGDTracking.eucNorm (st.1 - st.2) ∧
          ConstructiveSynthesis.SGDTracking.eucNorm (st.1 - st.2) =
            (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) ^ t *
              ConstructiveSynthesis.SGDTracking.eucNorm (w₀ - wStar₀) ∧
          ConstructiveSynthesis.SGDTracking.eucNorm (st.1 - st.2) <
            ConstructiveSynthesis.SGDTracking.eucNorm (stNext.1 - stNext.2)) ∧
        (∀ R : ℝ, ∃ t : ℕ,
          R < ConstructiveSynthesis.SGDTracking.eucNorm
            ((corrIterPair κ η sgn ρ_corr (w₀, wStar₀) t).1 -
              (corrIterPair κ η sgn ρ_corr (w₀, wStar₀) t).2))) ∧
    (∀ {R b_noise δ₀ : ℝ}, 0 ≤ R → 0 ≤ b_noise → 0 ≤ δ₀ →
      R < (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) * R +
          η * b_noise + δ₀ →
      ∃ (gradAt : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
        (s₀ : (Fin 1 → ℝ) × (Fin 1 → ℝ)),
        (∀ wStar, ConstructiveSynthesis.SGDTracking.IsMuLCocoercive μ L (gradAt wStar) wStar) ∧
        ConstructiveSynthesis.SGDTracking.trackingGuard R s₀ ∧
        ¬ Becoming.Viability.Kernel
            (ConstructiveSynthesis.SGDTracking.movingTargetProcess
              gradAt η b_noise (ρ_corr * R + δ₀))
            (ConstructiveSynthesis.SGDTracking.trackingGuard R) s₀) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d Ξ _ δ₀ σ_grad σ_shock R _hδ hσg hσs grad w wStar corrDrift hcoco ν
      gradNoise shockNoise hmeanG hmeanS hvarG hvarS hcorr hq_lt hR hcur
    have hstep := correlated_shock_rms_step hμL hη hσg hσs hcoco ν gradNoise shockNoise
      hmeanG hmeanS hvarG hvarS hcorr
    have hq_nn : 0 ≤ ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr :=
      add_nonneg (ConstructiveSynthesis.SGDTracking.contractRate_nonneg μ L η) hρ
    have hgap : 0 < 1 - (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) := by
      linarith
    have hball :
        (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) * R +
          (δ₀ + η * σ_grad + σ_shock) ≤ R := by
      have hmul := (div_le_iff₀ hgap).mp hR
      linarith
    have hcur_scaled :
        (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) *
            ConstructiveSynthesis.SGDTracking.eucNorm (w - wStar) ≤
          (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) * R :=
      mul_le_mul_of_nonneg_left hcur hq_nn
    linarith
  · intro hbreach w₀ wStar₀ hne
    let κ : ℝ := if |1 - η * L| ≤ |1 - η * μ| then μ else L
    have hκ_bounds : μ ≤ κ ∧ κ ≤ L := by
      dsimp only [κ]
      split_ifs
      · exact ⟨le_rfl, hμL⟩
      · exact ⟨hμL, le_rfl⟩
    have hκ_rate : |1 - η * κ| = ConstructiveSynthesis.SGDTracking.contractRate μ L η := by
      dsimp only [κ, ConstructiveSynthesis.SGDTracking.contractRate]
      split_ifs with h
      · exact (max_eq_left h).symm
      · exact (max_eq_right (le_of_not_ge h)).symm
    let sgn : ℝ := if 0 ≤ 1 - η * κ then 1 else -1
    have hsgn_abs : |sgn| = 1 := by
      dsimp only [sgn]
      split_ifs <;> norm_num
    have hsgn_mul : 1 - η * κ = sgn * |1 - η * κ| := by
      dsimp only [sgn]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [abs_of_neg (lt_of_not_ge h)]
        ring
    have he0 : 0 < ConstructiveSynthesis.SGDTracking.eucNorm (w₀ - wStar₀) :=
      ConstructiveSynthesis.SGDTracking.eucNorm_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hnorm_t : ∀ t : ℕ,
        ConstructiveSynthesis.SGDTracking.eucNorm
            ((corrIterPair κ η sgn ρ_corr (w₀, wStar₀) t).1 -
              (corrIterPair κ η sgn ρ_corr (w₀, wStar₀) t).2) =
          (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) ^ t *
            ConstructiveSynthesis.SGDTracking.eucNorm (w₀ - wStar₀) := by
      intro t
      rw [corrIterPair_sub κ η sgn ρ_corr hsgn_mul (w₀, wStar₀) t,
        ConstructiveSynthesis.SGDTracking.eucNorm_smul, abs_pow, abs_mul, hsgn_abs, one_mul,
        hκ_rate]
      have hq_nn : 0 ≤ ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr :=
        add_nonneg (ConstructiveSynthesis.SGDTracking.contractRate_nonneg μ L η) hρ
      rw [abs_of_nonneg hq_nn]
    refine ⟨κ, sgn, fun wStar =>
      ConstructiveSynthesis.SGDTracking.quad1DGrad_cocoercive hκ_bounds.1 hκ_bounds.2 wStar,
      ?_, ?_⟩
    · intro t
      dsimp only
      have hdrift_eq :
          ConstructiveSynthesis.SGDTracking.eucNorm
              ((corrIterPair κ η sgn ρ_corr (w₀, wStar₀) (t + 1)).2 -
                (corrIterPair κ η sgn ρ_corr (w₀, wStar₀) t).2) =
            ρ_corr * ConstructiveSynthesis.SGDTracking.eucNorm
              ((corrIterPair κ η sgn ρ_corr (w₀, wStar₀) t).1 -
                (corrIterPair κ η sgn ρ_corr (w₀, wStar₀) t).2) := by
        simp only [corrIterPair, add_sub_cancel_left,
          ConstructiveSynthesis.SGDTracking.eucNorm_smul, abs_mul, abs_neg, hsgn_abs, one_mul,
          abs_of_nonneg hρ]
      have hgrow :
          ConstructiveSynthesis.SGDTracking.eucNorm
              ((corrIterPair κ η sgn ρ_corr (w₀, wStar₀) t).1 -
                (corrIterPair κ η sgn ρ_corr (w₀, wStar₀) t).2) <
            ConstructiveSynthesis.SGDTracking.eucNorm
              ((corrIterPair κ η sgn ρ_corr (w₀, wStar₀) (t + 1)).1 -
                (corrIterPair κ η sgn ρ_corr (w₀, wStar₀) (t + 1)).2) := by
        rw [hnorm_t t, hnorm_t (t + 1), pow_succ]
        have hpow : 0 < (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) ^ t :=
          pow_pos (by linarith) t
        have hmul :
            (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) ^ t * 1 <
              (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) ^ t *
                (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) :=
          mul_lt_mul_of_pos_left hbreach hpow
        rw [mul_one] at hmul
        exact mul_lt_mul_of_pos_right hmul he0
      exact ⟨hdrift_eq, hnorm_t t, hgrow⟩
    · intro R
      set c : ℝ := (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) - 1
      have hc : 0 < c := by linarith
      obtain ⟨t, ht⟩ :=
        exists_nat_gt (R / (ConstructiveSynthesis.SGDTracking.eucNorm (w₀ - wStar₀) * c))
      refine ⟨t, ?_⟩
      rw [hnorm_t t]
      have hbern :
          1 + (t : ℝ) * c ≤
            (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) ^ t := by
        have h1 : 1 + c = ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr := by ring
        simpa [h1] using ConstructiveSynthesis.SGDTracking.bernoulli_pow_ge t hc.le
      have hpos : 0 < ConstructiveSynthesis.SGDTracking.eucNorm (w₀ - wStar₀) * c :=
        mul_pos he0 hc
      have hRlt : R < (t : ℝ) * (ConstructiveSynthesis.SGDTracking.eucNorm (w₀ - wStar₀) * c) :=
        (div_lt_iff₀ hpos).mp ht
      have hbound :
          (1 + (t : ℝ) * c) * ConstructiveSynthesis.SGDTracking.eucNorm (w₀ - wStar₀) ≤
            (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) ^ t *
              ConstructiveSynthesis.SGDTracking.eucNorm (w₀ - wStar₀) :=
        mul_le_mul_of_nonneg_right hbern he0.le
      nlinarith
  · intro R b_noise δ₀ hR hb hδ hexceed
    have hδ' : 0 ≤ ρ_corr * R + δ₀ := add_nonneg (mul_nonneg hρ hR) hδ
    have hex' :
        R < ConstructiveSynthesis.SGDTracking.contractRate μ L η * R +
          η * b_noise + (ρ_corr * R + δ₀) := by
      linarith
    exact ConstructiveSynthesis.SGDTracking.drift_exceeds_tracking_ball_wall
      hμL hη hR hb hδ' hex'

/-! ## Part 5: Rule-2 Empirical Humility (`Becoming.PremiseRecognition`) -/

/-- Empirical drift-envelope premise on a real-valued drift trajectory `tr : ℕ → ℝ`:
conditional drift remains within `[0, η_max]` at all future times `t`. -/
def DriftEnvelopePremise (η_max : ℝ) (tr : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, 0 ≤ tr t ∧ tr t ≤ η_max

/-- **6. Rule-2 No-Green-Light Empirical Humility (`nonmarkov_premise_no_green_light`):**
Directly joining `Becoming.PremiseRecognition.no_green_light_from_agreement` and
`monitorVerdict_never_true`: for every finite horizon `T : ℕ` and every envelope `η_max ≥ 0`,
no sound finite-horizon monitor `m : Becoming.PremiseRecognition.PremiseMonitor ℝ` can ever
certify (`monitorVerdict ≠ .t`) that an observed trajectory obeys `DriftEnvelopePremise η_max`
eternally; any breach trajectory agreeing on `0..T` receives `refutes = false` and verdict
`Becoming.Undecided.Value.u` across `0..T` while violating the envelope at all `t > T`. -/
theorem nonmarkov_premise_no_green_light {η_max η_breach : ℝ}
    (hη_nn : 0 ≤ η_max) (hbreach : η_max < η_breach) (T : ℕ) :
    ∃ trGood trBad : ℕ → ℝ,
      DriftEnvelopePremise η_max trGood ∧
      (∀ t, t ≤ T → trGood t = trBad t) ∧
      (∀ k : ℕ, ¬ DriftEnvelopePremise η_max (fun s => trBad (s + T + 1 + k))) ∧
      (∀ m : Becoming.PremiseRecognition.PremiseMonitor ℝ,
        Becoming.PremiseRecognition.MonitorSound (DriftEnvelopePremise η_max) id m →
        ∀ t, t ≤ T →
          m.refutes (Becoming.PremiseRecognition.tracePrefix
            (Becoming.PremiseRecognition.upStreamOf id trBad) t) = false ∧
          Becoming.PremiseRecognition.monitorVerdict m
            (Becoming.PremiseRecognition.tracePrefix
              (Becoming.PremiseRecognition.upStreamOf id trBad) t) = .u ∧
          Becoming.PremiseRecognition.monitorVerdict m
            (Becoming.PremiseRecognition.tracePrefix
              (Becoming.PremiseRecognition.upStreamOf id trBad) t) ≠ .t) := by
  let trGood : ℕ → ℝ := fun _ => 0
  let trBad : ℕ → ℝ := fun t => if t ≤ T then 0 else η_breach
  refine ⟨trGood, trBad, fun _ => ⟨le_rfl, hη_nn⟩, ?_, ?_, ?_⟩
  · intro t ht
    simp [trGood, trBad, ht]
  · intro k hp
    have hle : trBad (0 + T + 1 + k) ≤ η_max := (hp 0).2
    have hnot : ¬ (0 + T + 1 + k ≤ T) := by omega
    have hval : trBad (0 + T + 1 + k) = η_breach := if_neg hnot
    linarith
  · intro m hsound t ht
    exact Becoming.PremiseRecognition.no_green_light_from_agreement
      (DriftEnvelopePremise η_max) id T trGood trBad (fun _ => ⟨le_rfl, hη_nn⟩)
      (fun s hs => by simp [trGood, trBad, hs]) m hsound t ht

end OpenFrontier.NonMarkovRobustness
