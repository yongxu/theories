import Becoming.Viability
import ProbabilityCore.FiniteProbKrylov
import RealDynamics.FrobeniusResidual
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
# Non-Stationary Moving-Target SGD Tracking, Viability Kernels, & Instability Walls (`ConstructiveSynthesis.SGDTracking`)

Wave 3B Pillar 5b, 28 November 2026. Formalized in Lean 4.30.0-rc2 over `ℝ` using an
explicit Euclidean inner product on `Fin d → ℝ` (avoiding Mathlib's default `ℓ_∞` sup norm on pi
types), `Mathlib.Data.Real.Sqrt`, finite-support noise laws (`ProbabilityCore.FinDist`), and
the `0`-axiom viability invariance engine (`Becoming.Viability`). Every declaration depends only on
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with `0` `sorry`,
`0` `private`/`lemma`/`class`/unnamed `instance` declarations, and `0` forbidden market words.

## Main Results

1. **Explicit Euclidean Geometry on `Fin d → ℝ` (`eucDot`, `eucSqNorm`, `eucNorm`):**
   - Defines `eucDot x y := ∑ i, x i * y i`, `eucSqNorm x := eucDot x x`, and
     `eucNorm x := Real.sqrt (eucSqNorm x)`.
   - Proves exact bilinear expansion (`eucSqNorm_add`, `eucSqNorm_sub`, `eucSqNorm_smul`),
     quadratic-discriminant Cauchy–Schwarz (`abs_eucDot_le_mul_eucNorm`), and the Euclidean
     triangle inequality (`eucNorm_add_le`, `eucNorm_sub_le`).

2. **Star (One-Point) `μ`-`L` Cocoercivity & Sharp Contraction Across ALL `0 < η < 2 / L`:**
   - Defines star (one-point) `μ`-`L` cocoercivity anchored at equilibrium `wStar`,
     `IsMuLCocoercive μ L grad wStar` (`eucNorm (grad w - ((L+μ)/2) • e) ≤ ((L-μ)/2) * eucNorm e`),
     and proves exact equivalence to the anchored Baillon–Haddad / Nesterov inner-product
     inequality (`isMuLCocoercive_iff_inner_product`). At `w = wStar` the right side is `0`, so
     the definition forces `grad wStar = 0`. The condition is implied by global `μ`-strong convexity with
     `L`-smoothness when `wStar` is the minimizer (`grad wStar = 0`), and global convexity is not
     required (an example, not proved here: `g(x) = x * (2 + sin x)` satisfies
     star-cocoercivity at `0` with `μ = 1, L = 3` without global convexity).
   - Proves the sharp contraction law across every step size `η : ℝ`
     (`cocoercive_implies_grad_step_contraction`):
     `eucNorm ((w - η • grad w) - wStar) ≤ contractRate μ L η * eucNorm (w - wStar)`
     where `contractRate μ L η := max |1 - η * μ| |1 - η * L|`, with `0 ≤ contractRate μ L η < 1`
     across the entire stability interval `0 < η < 2 / L` (`contractRate_lt_one`) and optimal
     rate `(L - μ) / (L + μ)` at `η = 2 / (L + μ)` (`contractRate_optimal_step`).

3. **Moving-Target Tracking Ball, Pathwise `Becoming.Viability.Kernel`, & Stochastic RMS Recursion:**
   - Proves the one-step disturbed moving-target bound (`moving_target_one_step_tracking`):
     `eucNorm (noisyGradStep grad η w noise - wStarNext) ≤ q * eucNorm (w - wStar) + η * b_noise + δ_drift`.
   - Embeds moving-target noisy SGD directly as `Becoming.Viability.disturbed` and proves
     (`moving_target_sgd_certifies_kernel`, `moving_target_asymptotic_radius_certifies_kernel`):
     whenever `q * R + (η * b_noise + δ_drift) ≤ R`, the Euclidean tracking ball
     `trackingGuard R := fun s => eucNorm (s.1 - s.2) ≤ R` constructively forms a
     `Becoming.Viability.Certificate` and lies inside the eternal `Becoming.Viability.Kernel`,
     bounding every admissible trajectory at every time `t : ℕ`.
   - For finite-support zero-mean stochastic gradient noise (`∑ ξ, ν.w ξ • noise ξ = 0`) with
     variance bound `∑ ξ, ν.w ξ * eucSqNorm (noise ξ) ≤ σ ^ 2`, proves exact cross-term
     cancellation (`expected_sq_norm_zero_mean_noise`) and the Minkowski RMS tracking bound
     (`stochastic_rms_tracking_step`, `stochastic_rms_linear_step`, `stochastic_rms_ball_invariant`):
     `Real.sqrt (∑ ξ, ν.w ξ * eucSqNorm (nextErr ξ)) ≤ Real.sqrt (q ^ 2 * eucSqNorm e + η ^ 2 * σ ^ 2) + δ_drift`.

4. **Sharp Overshoot Instability Wall (`η > 2 / L`) & Drift-Ceiling Escape Wall:**
   - On the `1`-dimensional `L`-quadratic `quad1DGrad L wStar` (which satisfies `IsMuLCocoercive L L`),
     proves the exact geometric identity `eucNorm (w_t - wStar) = |1 - η * L| ^ t * eucNorm (w₀ - wStar)`,
     strict monotone growth every step, and unbounded divergence past every finite radius `R : ℝ`
     whenever `η > 2 / L` and `w₀ ≠ wStar` (`sgd_overshoot_diverges_wall`).
   - Proves exact 1-step sharpness (`moving_target_tracking_bound_sharp`) and the adverse-drift
     viability escape wall (`drift_exceeds_tracking_ball_wall`, `pure_drift_exceeds_tracking_ball_wall`):
     whenever `R < q * R + η * b_noise + δ_drift`, an explicit `IsMuLCocoercive μ L` witness
     starting on the boundary `eucNorm (w₀ - wStar₀) = R` exits `trackingGuard R` in `1` step,
     falsifying `Becoming.Viability.Kernel`.

What is not shown (`Rule 2`): non-convex loss landscapes without star-cocoercivity, heavy-tailed
unbounded-variance noise, adaptive/momentum step schedules, or empirical estimation of `μ`, `L`,
`σ`, and `δ_drift`.
-/

namespace ConstructiveSynthesis.SGDTracking

open scoped BigOperators
open Classical

/-! ## Part 1: Explicit Euclidean Inner Product & Norm on `Fin d → ℝ` (re-exported from `RealDynamics.FrobeniusResidual`) -/

export PassThrough (
  eucDot eucSqNorm eucNorm
  eucDot_comm eucDot_zero_left eucDot_zero_right
  eucDot_add_left eucDot_add_right eucDot_sub_left eucDot_sub_right
  eucDot_neg_left eucDot_neg_right eucDot_smul_left eucDot_smul_right
  eucSqNorm_nonneg eucSqNorm_zero eucSqNorm_neg eucSqNorm_eq_zero_iff
  eucSqNorm_add eucSqNorm_sub eucSqNorm_smul
  eucNorm_nonneg eucNorm_sq eucNorm_zero eucNorm_neg eucNorm_sub_comm eucNorm_smul
  eucNorm_eq_zero_iff eucNorm_pos_of_ne_zero eucNorm_fin1
  eucDot_sq_le_mul_eucSqNorm abs_eucDot_le_mul_eucNorm eucDot_le_mul_eucNorm
  eucNorm_add_le eucNorm_sub_le
)
/-! ## Part 2: Star (One-Point) `μ`-`L` Cocoercivity & Sharp Contraction Across `0 < η < 2 / L` -/

/-- Star (one-point) `μ`-`L` cocoercivity of a gradient map `grad` anchored at equilibrium
    `wStar`: `‖grad w - ((L + μ) / 2) • (w - wStar)‖₂ ≤ ((L - μ) / 2) * ‖w - wStar‖₂`.
    At `w = wStar` the right side is `0`, so it forces `grad wStar = 0`. Implied by global `μ`-strong convexity with
    `L`-smoothness when `wStar` is the minimizer (`grad wStar = 0`); global convexity is not
    required (an example, not proved here: `g(x) = x * (2 + sin x)` satisfies
    star-cocoercivity at `0` with `μ = 1, L = 3` without global convexity). -/
def IsMuLCocoercive {d : ℕ} (μ L : ℝ)
    (grad : (Fin d → ℝ) → (Fin d → ℝ)) (wStar : Fin d → ℝ) : Prop :=
  ∀ w : Fin d → ℝ,
    eucNorm (grad w - ((L + μ) / 2) • (w - wStar)) ≤ ((L - μ) / 2) * eucNorm (w - wStar)

/-- Equivalence of star (one-point) `μ`-`L` cocoercivity anchored at `wStar` with the
    one-point Baillon–Haddad / Nesterov inner-product inequality
    `‖grad w‖₂² + μ L ‖w - wStar‖₂² ≤ (L + μ) ⟨grad w, w - wStar⟩` (implied by global
    `μ`-strong convexity with `L`-smoothness when `wStar` is the minimizer, `grad wStar = 0`;
    global convexity is not required). -/
theorem isMuLCocoercive_iff_inner_product {d : ℕ} {μ L : ℝ} (hμL : μ ≤ L)
    (grad : (Fin d → ℝ) → (Fin d → ℝ)) (wStar : Fin d → ℝ) :
    IsMuLCocoercive μ L grad wStar ↔
      ∀ w : Fin d → ℝ,
        eucSqNorm (grad w) + μ * L * eucSqNorm (w - wStar) ≤
          (L + μ) * eucDot (grad w) (w - wStar) := by
  have hrad : 0 ≤ (L - μ) / 2 := by linarith
  constructor
  · intro h w
    have hw := h w
    have hrhs_nn : 0 ≤ ((L - μ) / 2) * eucNorm (w - wStar) :=
      mul_nonneg hrad (eucNorm_nonneg _)
    have hsq : (eucNorm (grad w - ((L + μ) / 2) • (w - wStar))) ^ 2 ≤
        (((L - μ) / 2) * eucNorm (w - wStar)) ^ 2 :=
      pow_le_pow_left₀ (eucNorm_nonneg _) hw 2
    rw [eucNorm_sq, eucSqNorm_sub, eucDot_smul_right, eucSqNorm_smul, mul_pow, eucNorm_sq] at hsq
    nlinarith
  · intro h w
    have hw := h w
    have hrhs_nn : 0 ≤ ((L - μ) / 2) * eucNorm (w - wStar) :=
      mul_nonneg hrad (eucNorm_nonneg _)
    have hsq : eucSqNorm (grad w - ((L + μ) / 2) • (w - wStar)) ≤
        (((L - μ) / 2) * eucNorm (w - wStar)) ^ 2 := by
      rw [eucSqNorm_sub, eucDot_smul_right, eucSqNorm_smul, mul_pow, eucNorm_sq]
      nlinarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hrhs_nn] at hsqrt
    exact hsqrt

/-- Sharp exact contraction factor `max |1 - η * μ| |1 - η * L|` for a gradient step of size `η`. -/
def contractRate (μ L η : ℝ) : ℝ :=
  max |1 - η * μ| |1 - η * L|

theorem contractRate_nonneg (μ L η : ℝ) :
    0 ≤ contractRate μ L η :=
  le_trans (abs_nonneg _) (le_max_left _ _)

/-- Exact identity `|a| + b = max |a + b| |a - b|` for every `a : ℝ` and `0 ≤ b`. -/
theorem abs_add_eq_max_abs (a b : ℝ) (hb : 0 ≤ b) :
    |a| + b = max |a + b| |a - b| := by
  rcases le_total 0 a with ha | ha
  · have h1 : |a| = a := abs_of_nonneg ha
    have h2 : |a + b| = a + b := abs_of_nonneg (by linarith)
    have h3 : |a - b| ≤ a + b := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [h1, max_eq_left (by linarith [h2, h3]), h2]
  · have h1 : |a| = -a := abs_of_nonpos ha
    have h2 : |a - b| = b - a := by
      rw [abs_of_nonpos (by linarith)]
      ring
    have h3 : |a + b| ≤ b - a := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [h1, max_eq_right (by linarith [h2, h3]), h2]
    ring

/-- **Sharp Contraction Under `μ`-`L` Cocoercivity (All `η : ℝ`):**
    Every gradient step contracts (or amplifies) distance to `wStar` by at most
    `contractRate μ L η = max |1 - η * μ| |1 - η * L|`. -/
theorem cocoercive_implies_grad_step_contraction {d : ℕ} {μ L η : ℝ}
    (hμL : μ ≤ L) {grad : (Fin d → ℝ) → (Fin d → ℝ)} {wStar : Fin d → ℝ}
    (hcoco : IsMuLCocoercive μ L grad wStar) (w : Fin d → ℝ) :
    eucNorm ((w - η • grad w) - wStar) ≤ contractRate μ L η * eucNorm (w - wStar) := by
  let e : Fin d → ℝ := w - wStar
  let mid : ℝ := (L + μ) / 2
  let rad : ℝ := (L - μ) / 2
  have hdecomp : (w - η • grad w) - wStar =
      (1 - η * mid) • e + (-η) • (grad w - mid • e) := by
    funext i
    simp only [e, mid, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have htri : eucNorm ((w - η • grad w) - wStar) ≤
      |1 - η * mid| * eucNorm e + |η| * eucNorm (grad w - mid • e) := by
    rw [hdecomp]
    calc eucNorm ((1 - η * mid) • e + (-η) • (grad w - mid • e))
        ≤ eucNorm ((1 - η * mid) • e) + eucNorm ((-η) • (grad w - mid • e)) :=
          eucNorm_add_le _ _
      _ = |1 - η * mid| * eucNorm e + |-η| * eucNorm (grad w - mid • e) := by
          rw [eucNorm_smul, eucNorm_smul]
      _ = |1 - η * mid| * eucNorm e + |η| * eucNorm (grad w - mid • e) := by
          rw [abs_neg]
  have hstep : eucNorm ((w - η • grad w) - wStar) ≤
      (|1 - η * mid| + |η| * rad) * eucNorm e := by
    have hc : |η| * eucNorm (grad w - mid • e) ≤ |η| * (rad * eucNorm e) :=
      mul_le_mul_of_nonneg_left (hcoco w) (abs_nonneg η)
    linarith
  have hrate : |1 - η * mid| + |η| * rad = contractRate μ L η := by
    have hrad_nn : 0 ≤ rad := by simp only [rad]; linarith
    have hb_nn : 0 ≤ |η| * rad := mul_nonneg (abs_nonneg η) hrad_nn
    rw [abs_add_eq_max_abs (1 - η * mid) (|η| * rad) hb_nn]
    rcases le_total 0 η with hη | hη
    · rw [abs_of_nonneg hη]
      unfold contractRate
      have hplus : 1 - η * mid + η * rad = 1 - η * μ := by simp only [mid, rad]; ring
      have hminus : 1 - η * mid - η * rad = 1 - η * L := by simp only [mid, rad]; ring
      rw [hplus, hminus]
    · rw [abs_of_nonpos hη]
      unfold contractRate
      have hplus : 1 - η * mid + -η * rad = 1 - η * L := by simp only [mid, rad]; ring
      have hminus : 1 - η * mid - -η * rad = 1 - η * μ := by simp only [mid, rad]; ring
      rw [hplus, hminus, max_comm]
  rw [hrate] at hstep
  exact hstep

/-- Across the entire stability interval `0 < η < 2 / L`, `contractRate μ L η` lies strictly
    inside `[0, 1)`. -/
theorem contractRate_lt_one {μ L η : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hη0 : 0 < η) (hηL : η < 2 / L) :
    0 ≤ contractRate μ L η ∧ contractRate μ L η < 1 := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hηL2 : η * L < 2 := (lt_div_iff₀ hL).mp hηL
  have hημ0 : 0 < η * μ := mul_pos hη0 hμ
  have hημL : η * μ ≤ η * L := mul_le_mul_of_nonneg_left hμL hη0.le
  refine ⟨contractRate_nonneg μ L η, ?_⟩
  unfold contractRate
  refine max_lt ?_ ?_
  · exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- At the optimal step size `η = 2 / (L + μ)`, the contraction rate equals `(L - μ) / (L + μ)`. -/
theorem contractRate_optimal_step {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    contractRate μ L (2 / (L + μ)) = (L - μ) / (L + μ) := by
  have hpos : 0 < L + μ := by linarith
  have h1 : 1 - 2 / (L + μ) * μ = (L - μ) / (L + μ) := by
    field_simp [hpos.ne']
    ring
  have h2 : 1 - 2 / (L + μ) * L = -((L - μ) / (L + μ)) := by
    field_simp [hpos.ne']
    ring
  have hnn : 0 ≤ (L - μ) / (L + μ) := div_nonneg (by linarith) hpos.le
  unfold contractRate
  rw [h1, h2, abs_neg, abs_of_nonneg hnn, max_self]

/-! ## Part 3: Moving-Target Tracking Ball, `Becoming.Viability.Kernel`, & Stochastic RMS Bound -/

/-- One noisy gradient step `w - η • (grad w + noise)`. -/
def noisyGradStep {d : ℕ} (grad : (Fin d → ℝ) → (Fin d → ℝ)) (η : ℝ)
    (w noise : Fin d → ℝ) : Fin d → ℝ :=
  w - η • (grad w + noise)

/-- **One-Step Moving-Target Noisy Tracking Recursion:**
    Under `IsMuLCocoercive μ L grad wStar`, bounded gradient noise `eucNorm noise ≤ b_noise`,
    and bounded target drift `eucNorm (wStarNext - wStar) ≤ δ_drift`, the tracking error contracts
    with additive floor `η * b_noise + δ_drift`. -/
theorem moving_target_one_step_tracking {d : ℕ} {μ L η b_noise δ_drift : ℝ}
    (hμL : μ ≤ L) (hη : 0 ≤ η)
    {grad : (Fin d → ℝ) → (Fin d → ℝ)} {w wStar wStarNext noise : Fin d → ℝ}
    (hcoco : IsMuLCocoercive μ L grad wStar)
    (hnoise : eucNorm noise ≤ b_noise)
    (hdrift : eucNorm (wStarNext - wStar) ≤ δ_drift) :
    eucNorm (noisyGradStep grad η w noise - wStarNext) ≤
      contractRate μ L η * eucNorm (w - wStar) + η * b_noise + δ_drift := by
  have hdecomp : noisyGradStep grad η w noise - wStarNext =
      ((w - η • grad w) - wStar) + ((-η) • noise + (wStar - wStarNext)) := by
    funext i
    simp only [noisyGradStep, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdet := cocoercive_implies_grad_step_contraction (η := η) hμL hcoco w
  have hn : eucNorm ((-η) • noise) ≤ η * b_noise := by
    rw [eucNorm_smul, abs_neg, abs_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left hnoise hη
  have hd : eucNorm (wStar - wStarNext) ≤ δ_drift := by
    rw [eucNorm_sub_comm]
    exact hdrift
  rw [hdecomp]
  calc eucNorm (((w - η • grad w) - wStar) + ((-η) • noise + (wStar - wStarNext)))
      ≤ eucNorm ((w - η • grad w) - wStar) +
          eucNorm ((-η) • noise + (wStar - wStarNext)) := eucNorm_add_le _ _
    _ ≤ eucNorm ((w - η • grad w) - wStar) +
          (eucNorm ((-η) • noise) + eucNorm (wStar - wStarNext)) := by
        linarith [eucNorm_add_le ((-η) • noise) (wStar - wStarNext)]
    _ ≤ contractRate μ L η * eucNorm (w - wStar) + η * b_noise + δ_drift := by
        linarith

/-- State transition law for moving-target noisy SGD on state `(w, wStar)` driven by
    disturbance `(noise, drift)`. -/
def movingTargetLaw {d : ℕ}
    (gradAt : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) (η : ℝ)
    (s u : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (noisyGradStep (gradAt s.2) η s.1 u.1, s.2 + u.2)

/-- Admissible noise-and-drift envelope `eucNorm noise ≤ b_noise ∧ eucNorm drift ≤ δ_drift`. -/
def admissibleDisturbance {d : ℕ} (b_noise δ_drift : ℝ)
    (u : (Fin d → ℝ) × (Fin d → ℝ)) : Prop :=
  eucNorm u.1 ≤ b_noise ∧ eucNorm u.2 ≤ δ_drift

/-- Euclidean tracking-ball guard `eucNorm (w - wStar) ≤ R`. -/
def trackingGuard {d : ℕ} (R : ℝ) (s : (Fin d → ℝ) × (Fin d → ℝ)) : Prop :=
  eucNorm (s.1 - s.2) ≤ R

/-- Moving-target SGD embedded directly as a `Becoming.Viability.disturbed` process. -/
def movingTargetProcess {d : ℕ}
    (gradAt : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) (η b_noise δ_drift : ℝ) :
    Generative.Process ((Fin d → ℝ) × (Fin d → ℝ)) ((Fin d → ℝ) × (Fin d → ℝ)) :=
  Becoming.Viability.disturbed (movingTargetLaw gradAt η) (admissibleDisturbance b_noise δ_drift)

/-- **Pathwise `Becoming.Viability.Kernel` Certificate for Moving-Target SGD:**
    Whenever `contractRate μ L η * R + (η * b_noise + δ_drift) ≤ R`, the Euclidean tracking ball
    `trackingGuard R` constructively certifies a `Becoming.Viability.Certificate` and lies inside
    the eternal `Becoming.Viability.Kernel`, ensuring every admissible trajectory remains inside
    the ball at all times `t : ℕ`. -/
theorem moving_target_sgd_certifies_kernel {d : ℕ} {μ L η b_noise δ_drift R : ℝ}
    (hμL : μ ≤ L) (hη : 0 ≤ η)
    (gradAt : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (hcoco : ∀ wStar, IsMuLCocoercive μ L (gradAt wStar) wStar)
    (hball : contractRate μ L η * R + (η * b_noise + δ_drift) ≤ R) :
    Becoming.Viability.Certificate
        (movingTargetProcess gradAt η b_noise δ_drift) (trackingGuard R) (trackingGuard R) ∧
    (∀ s, trackingGuard R s →
      Becoming.Viability.Kernel
        (movingTargetProcess gradAt η b_noise δ_drift) (trackingGuard R) s) ∧
    (∀ s, trackingGuard R s →
      ∀ dist : ℕ → (Fin d → ℝ) × (Fin d → ℝ),
        (∀ t, admissibleDisturbance b_noise δ_drift (dist t)) →
        ∀ t : ℕ, trackingGuard R (Becoming.Viability.history (movingTargetLaw gradAt η) s dist t)) := by
  have hcert : Becoming.Viability.Certificate
      (movingTargetProcess gradAt η b_noise δ_drift) (trackingGuard R) (trackingGuard R) := by
    rw [movingTargetProcess, Becoming.Viability.certificate_disturbed_iff]
    refine ⟨fun _ hs => hs, fun s u hadm hs => ?_⟩
    unfold trackingGuard movingTargetLaw
    have hdrift : eucNorm ((s.2 + u.2) - s.2) ≤ δ_drift := by
      simpa [add_sub_cancel_left] using hadm.2
    have hstep := moving_target_one_step_tracking (w := s.1) hμL hη (hcoco s.2) hadm.1 hdrift
    have hq_nn : 0 ≤ contractRate μ L η := contractRate_nonneg μ L η
    have hmul : contractRate μ L η * eucNorm (s.1 - s.2) ≤ contractRate μ L η * R :=
      mul_le_mul_of_nonneg_left hs hq_nn
    linarith
  have hkern : ∀ s, trackingGuard R s →
      Becoming.Viability.Kernel
        (movingTargetProcess gradAt η b_noise δ_drift) (trackingGuard R) s :=
    fun _ hs => hcert.kernel hs
  have hhist : ∀ s, trackingGuard R s →
      ∀ dist : ℕ → (Fin d → ℝ) × (Fin d → ℝ),
        (∀ t, admissibleDisturbance b_noise δ_drift (dist t)) →
        ∀ t : ℕ, trackingGuard R (Becoming.Viability.history (movingTargetLaw gradAt η) s dist t) :=
    fun s hs dist hadm t =>
      hkern s hs _ (Becoming.Viability.history_reach hadm t)
  exact ⟨hcert, hkern, hhist⟩

/-- Closed-form steady-state tracking radius certificate across `0 < η < 2 / L`:
    every radius `R ≥ (η * b_noise + δ_drift) / (1 - contractRate μ L η)` certifies the eternal
    `Becoming.Viability.Kernel`. -/
theorem moving_target_asymptotic_radius_certifies_kernel {d : ℕ}
    {μ L η b_noise δ_drift R : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hη0 : 0 < η) (hηL : η < 2 / L)
    (gradAt : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (hcoco : ∀ wStar, IsMuLCocoercive μ L (gradAt wStar) wStar)
    (hR : (η * b_noise + δ_drift) / (1 - contractRate μ L η) ≤ R) :
    Becoming.Viability.Certificate
      (movingTargetProcess gradAt η b_noise δ_drift) (trackingGuard R) (trackingGuard R) ∧
    ∀ s, trackingGuard R s →
      Becoming.Viability.Kernel
        (movingTargetProcess gradAt η b_noise δ_drift) (trackingGuard R) s := by
  have hq := contractRate_lt_one hμ hμL hη0 hηL
  have hgap : 0 < 1 - contractRate μ L η := by linarith
  have hball : contractRate μ L η * R + (η * b_noise + δ_drift) ≤ R := by
    have hmul := (div_le_iff₀ hgap).mp hR
    linarith
  have hres := moving_target_sgd_certifies_kernel hμL hη0.le gradAt hcoco hball
  exact ⟨hres.1, hres.2.1⟩

/-- **Exact Cross-Term Cancellation Under Zero-Mean Finite-Support Noise:**
    For any finite-support zero-mean noise distribution `ν`, subtracting `η • noise ξ` from any
    deterministic vector `v` obeys the exact Pythagorean identity
    `E[‖v - η • ξ‖₂²] = ‖v‖₂² + η² E[‖ξ‖₂²]`. -/
theorem expected_sq_norm_zero_mean_noise {d : ℕ} {Ξ : Type} [Fintype Ξ]
    (ν : ProbabilityCore.FinDist Ξ) (noise : Ξ → (Fin d → ℝ))
    (hmean : ∑ ξ : Ξ, ν.w ξ • noise ξ = 0)
    (v : Fin d → ℝ) (η : ℝ) :
    ∑ ξ : Ξ, ν.w ξ * eucSqNorm (v - η • noise ξ) =
      eucSqNorm v + η ^ 2 * ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noise ξ) := by
  have hcoord : ∀ i : Fin d, ∑ ξ : Ξ, ν.w ξ * noise ξ i = 0 := by
    intro i
    have hi := congrFun hmean i
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
  have hcross : ∑ ξ : Ξ, ν.w ξ * eucDot v (noise ξ) = 0 := by
    unfold eucDot
    calc ∑ ξ : Ξ, ν.w ξ * ∑ i : Fin d, v i * noise ξ i
        = ∑ ξ : Ξ, ∑ i : Fin d, v i * (ν.w ξ * noise ξ i) := by
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin d, ∑ ξ : Ξ, v i * (ν.w ξ * noise ξ i) := Finset.sum_comm
      _ = ∑ i : Fin d, v i * ∑ ξ : Ξ, ν.w ξ * noise ξ i := by
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hcoord i, mul_zero]
  have hexpand : ∀ ξ : Ξ,
      ν.w ξ * eucSqNorm (v - η • noise ξ) =
      ν.w ξ * eucSqNorm v + (-2 * η) * (ν.w ξ * eucDot v (noise ξ)) +
        η ^ 2 * (ν.w ξ * eucSqNorm (noise ξ)) := by
    intro ξ
    rw [eucSqNorm_sub, eucDot_smul_right, eucSqNorm_smul]
    ring
  rw [Finset.sum_congr rfl fun ξ _ => hexpand ξ, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ν.sum_eq_one, one_mul, ← Finset.mul_sum, hcross, mul_zero, add_zero,
    ← Finset.mul_sum]

/-- **Stochastic RMS Moving-Target Tracking Step:**
    For zero-mean finite-support noise with variance at most `σ²` and target drift at most
    `δ_drift`, exact cross-term cancellation yields the Minkowski RMS recursion
    `√(E[‖nextErr‖₂²]) ≤ √(q² ‖w - wStar‖₂² + η² σ²) + δ_drift`. -/
theorem stochastic_rms_tracking_step {d : ℕ} {Ξ : Type} [Fintype Ξ]
    {μ L η σ δ_drift : ℝ} (hμL : μ ≤ L) (hδ : 0 ≤ δ_drift)
    {grad : (Fin d → ℝ) → (Fin d → ℝ)} {w wStar wStarNext : Fin d → ℝ}
    (hcoco : IsMuLCocoercive μ L grad wStar)
    (ν : ProbabilityCore.FinDist Ξ) (noise : Ξ → (Fin d → ℝ))
    (hmean : ∑ ξ : Ξ, ν.w ξ • noise ξ = 0)
    (hvar : ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noise ξ) ≤ σ ^ 2)
    (hdrift : eucNorm (wStarNext - wStar) ≤ δ_drift) :
    Real.sqrt (∑ ξ : Ξ, ν.w ξ * eucSqNorm (noisyGradStep grad η w (noise ξ) - wStarNext)) ≤
      Real.sqrt (contractRate μ L η ^ 2 * eucSqNorm (w - wStar) + η ^ 2 * σ ^ 2) + δ_drift := by
  let detErr : Fin d → ℝ := (w - η • grad w) - wStar
  let driftVec : Fin d → ℝ := wStar - wStarNext
  let A : ℝ := Real.sqrt (contractRate μ L η ^ 2 * eucSqNorm (w - wStar) + η ^ 2 * σ ^ 2)
  have hrew : ∀ ξ : Ξ,
      noisyGradStep grad η w (noise ξ) - wStarNext = (detErr + driftVec) - η • noise ξ := by
    intro ξ
    funext i
    simp only [noisyGradStep, detErr, driftVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hpyth :
      ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noisyGradStep grad η w (noise ξ) - wStarNext) =
      eucSqNorm (detErr + driftVec) + η ^ 2 * ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noise ξ) := by
    have hcongr :
        ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noisyGradStep grad η w (noise ξ) - wStarNext) =
        ∑ ξ : Ξ, ν.w ξ * eucSqNorm ((detErr + driftVec) - η • noise ξ) :=
      Finset.sum_congr rfl fun ξ _ => by rw [hrew ξ]
    rw [hcongr]
    exact expected_sq_norm_zero_mean_noise ν noise hmean (detErr + driftVec) η
  have hdet_norm : eucNorm detErr ≤ contractRate μ L η * eucNorm (w - wStar) :=
    cocoercive_implies_grad_step_contraction (η := η) hμL hcoco w
  have hdet_sq : eucSqNorm detErr ≤ contractRate μ L η ^ 2 * eucSqNorm (w - wStar) := by
    have hsq := pow_le_pow_left₀ (eucNorm_nonneg detErr) hdet_norm 2
    rw [eucNorm_sq, mul_pow, eucNorm_sq] at hsq
    exact hsq
  have hdet_le_A : eucNorm detErr ≤ A := by
    have hnn : 0 ≤ η ^ 2 * σ ^ 2 := mul_nonneg (sq_nonneg η) (sq_nonneg σ)
    have hle : eucSqNorm detErr ≤
        contractRate μ L η ^ 2 * eucSqNorm (w - wStar) + η ^ 2 * σ ^ 2 := by linarith
    exact Real.sqrt_le_sqrt hle
  have hdrift_norm : eucNorm driftVec ≤ δ_drift := by
    simpa [driftVec, eucNorm_sub_comm] using hdrift
  have hA_sq : A ^ 2 = contractRate μ L η ^ 2 * eucSqNorm (w - wStar) + η ^ 2 * σ ^ 2 :=
    Real.sq_sqrt (add_nonneg (mul_nonneg (sq_nonneg _) (eucSqNorm_nonneg _))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hvar_scaled : η ^ 2 * ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noise ξ) ≤ η ^ 2 * σ ^ 2 :=
    mul_le_mul_of_nonneg_left hvar (sq_nonneg η)
  have hsum_sq :
      eucSqNorm (detErr + driftVec) + η ^ 2 * ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noise ξ) ≤
      (A + δ_drift) ^ 2 := by
    rw [eucSqNorm_add]
    have hcs := eucDot_le_mul_eucNorm detErr driftVec
    have hdrift_sq : eucSqNorm driftVec ≤ δ_drift ^ 2 := by
      have hsq := pow_le_pow_left₀ (eucNorm_nonneg driftVec) hdrift_norm 2
      rwa [eucNorm_sq] at hsq
    have hcross_le : eucNorm detErr * eucNorm driftVec ≤ A * δ_drift :=
      mul_le_mul hdet_le_A hdrift_norm (eucNorm_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hrhs_nn : 0 ≤ A + δ_drift := add_nonneg (Real.sqrt_nonneg _) hδ
  rw [hpyth]
  have hsqrt := Real.sqrt_le_sqrt hsum_sq
  rwa [Real.sqrt_sq hrhs_nn] at hsqrt

/-- Linearized RMS tracking bound `√(E[‖nextErr‖₂²]) ≤ q * ‖w - wStar‖₂ + η * σ + δ_drift`. -/
theorem stochastic_rms_linear_step {d : ℕ} {Ξ : Type} [Fintype Ξ]
    {μ L η σ δ_drift : ℝ} (hμL : μ ≤ L) (hη : 0 ≤ η) (hσ : 0 ≤ σ) (hδ : 0 ≤ δ_drift)
    {grad : (Fin d → ℝ) → (Fin d → ℝ)} {w wStar wStarNext : Fin d → ℝ}
    (hcoco : IsMuLCocoercive μ L grad wStar)
    (ν : ProbabilityCore.FinDist Ξ) (noise : Ξ → (Fin d → ℝ))
    (hmean : ∑ ξ : Ξ, ν.w ξ • noise ξ = 0)
    (hvar : ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noise ξ) ≤ σ ^ 2)
    (hdrift : eucNorm (wStarNext - wStar) ≤ δ_drift) :
    Real.sqrt (∑ ξ : Ξ, ν.w ξ * eucSqNorm (noisyGradStep grad η w (noise ξ) - wStarNext)) ≤
      contractRate μ L η * eucNorm (w - wStar) + η * σ + δ_drift := by
  have hstep := stochastic_rms_tracking_step (η := η) (w := w) hμL hδ hcoco ν noise hmean hvar hdrift
  have ha_nn : 0 ≤ contractRate μ L η * eucNorm (w - wStar) :=
    mul_nonneg (contractRate_nonneg μ L η) (eucNorm_nonneg _)
  have hb_nn : 0 ≤ η * σ := mul_nonneg hη hσ
  have hsq : contractRate μ L η ^ 2 * eucSqNorm (w - wStar) + η ^ 2 * σ ^ 2 ≤
      (contractRate μ L η * eucNorm (w - wStar) + η * σ) ^ 2 := by
    have hnorm := eucNorm_sq (w - wStar)
    nlinarith
  have hsqrt : Real.sqrt (contractRate μ L η ^ 2 * eucSqNorm (w - wStar) + η ^ 2 * σ ^ 2) ≤
      contractRate μ L η * eucNorm (w - wStar) + η * σ := by
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (add_nonneg ha_nn hb_nn)] at h1
  linarith

/-- One-step RMS ball invariance: if `eucNorm (w - wStar) ≤ R` and
    `contractRate μ L η * R + η * σ + δ_drift ≤ R`, the next-step RMS error remains `≤ R`. -/
theorem stochastic_rms_ball_invariant {d : ℕ} {Ξ : Type} [Fintype Ξ]
    {μ L η σ δ_drift R : ℝ} (hμL : μ ≤ L) (hη : 0 ≤ η) (hσ : 0 ≤ σ) (hδ : 0 ≤ δ_drift)
    {grad : (Fin d → ℝ) → (Fin d → ℝ)} {w wStar wStarNext : Fin d → ℝ}
    (hcoco : IsMuLCocoercive μ L grad wStar)
    (ν : ProbabilityCore.FinDist Ξ) (noise : Ξ → (Fin d → ℝ))
    (hmean : ∑ ξ : Ξ, ν.w ξ • noise ξ = 0)
    (hvar : ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noise ξ) ≤ σ ^ 2)
    (hdrift : eucNorm (wStarNext - wStar) ≤ δ_drift)
    (hcur : eucNorm (w - wStar) ≤ R)
    (hball : contractRate μ L η * R + η * σ + δ_drift ≤ R) :
    Real.sqrt (∑ ξ : Ξ, ν.w ξ * eucSqNorm (noisyGradStep grad η w (noise ξ) - wStarNext)) ≤ R := by
  have hlin := stochastic_rms_linear_step (w := w) hμL hη hσ hδ hcoco ν noise hmean hvar hdrift
  have hmul : contractRate μ L η * eucNorm (w - wStar) ≤ contractRate μ L η * R :=
    mul_le_mul_of_nonneg_left hcur (contractRate_nonneg μ L η)
  linarith

/-! ## Part 4: Multi-Step Iterated Stochastic RMS Tracking & Horizon-Uniform Ball Invariance -/

/-- Discrete Jensen inequality for square root under a finite probability law `ν`:
`∑ ξ, ν.w ξ * √(f ξ) ≤ √(∑ ξ, ν.w ξ * f ξ)` (via finite Cauchy–Schwarz). -/
theorem finDist_sum_sqrt_le_sqrt_sum {Ξ : Type} [Fintype Ξ]
    (ν : ProbabilityCore.FinDist Ξ) (f : Ξ → ℝ) (hf : ∀ ξ, 0 ≤ f ξ) :
    ∑ ξ : Ξ, ν.w ξ * Real.sqrt (f ξ) ≤ Real.sqrt (∑ ξ : Ξ, ν.w ξ * f ξ) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset Ξ))
    (f := fun ξ => Real.sqrt (ν.w ξ))
    (g := fun ξ => Real.sqrt (ν.w ξ) * Real.sqrt (f ξ))
  have hlhs : ∑ ξ : Ξ, Real.sqrt (ν.w ξ) * (Real.sqrt (ν.w ξ) * Real.sqrt (f ξ)) =
      ∑ ξ : Ξ, ν.w ξ * Real.sqrt (f ξ) := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (ν.nonneg ξ)]
  have hrhs1 : ∑ ξ : Ξ, Real.sqrt (ν.w ξ) ^ 2 = 1 := by
    calc ∑ ξ : Ξ, Real.sqrt (ν.w ξ) ^ 2 = ∑ ξ : Ξ, ν.w ξ :=
          Finset.sum_congr rfl fun ξ _ => Real.sq_sqrt (ν.nonneg ξ)
      _ = 1 := ν.sum_eq_one
  have hrhs2 : ∑ ξ : Ξ, (Real.sqrt (ν.w ξ) * Real.sqrt (f ξ)) ^ 2 =
      ∑ ξ : Ξ, ν.w ξ * f ξ := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [mul_pow, Real.sq_sqrt (ν.nonneg ξ), Real.sq_sqrt (hf ξ)]
  rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
  have hsum_nn : 0 ≤ ∑ ξ : Ξ, ν.w ξ * Real.sqrt (f ξ) :=
    Finset.sum_nonneg fun ξ _ => mul_nonneg (ν.nonneg ξ) (Real.sqrt_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hcs
  rwa [Real.sqrt_sq hsum_nn] at hsqrt

/-- Quadratic Jensen lifting for affine RMS recursions: for `a, b ≥ 0` and `f ≥ 0`,
`∑ ξ, ν.w ξ * (a * √(f ξ) + b)² ≤ (a * √(∑ ξ, ν.w ξ * f ξ) + b)²`. -/
theorem finDist_affine_sqrt_sq_le {Ξ : Type} [Fintype Ξ]
    (ν : ProbabilityCore.FinDist Ξ) (f : Ξ → ℝ) (hf : ∀ ξ, 0 ≤ f ξ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ ξ : Ξ, ν.w ξ * (a * Real.sqrt (f ξ) + b) ^ 2 ≤
      (a * Real.sqrt (∑ ξ : Ξ, ν.w ξ * f ξ) + b) ^ 2 := by
  have hExpand : ∀ ξ : Ξ,
      ν.w ξ * (a * Real.sqrt (f ξ) + b) ^ 2 =
        a ^ 2 * (ν.w ξ * f ξ) + (2 * a * b) * (ν.w ξ * Real.sqrt (f ξ)) + b ^ 2 * ν.w ξ := by
    intro ξ
    have hsq : Real.sqrt (f ξ) ^ 2 = f ξ := Real.sq_sqrt (hf ξ)
    calc ν.w ξ * (a * Real.sqrt (f ξ) + b) ^ 2
        = a ^ 2 * (ν.w ξ * Real.sqrt (f ξ) ^ 2) +
            (2 * a * b) * (ν.w ξ * Real.sqrt (f ξ)) + b ^ 2 * ν.w ξ := by ring
      _ = a ^ 2 * (ν.w ξ * f ξ) +
            (2 * a * b) * (ν.w ξ * Real.sqrt (f ξ)) + b ^ 2 * ν.w ξ := by rw [hsq]
  rw [Finset.sum_congr rfl fun ξ _ => hExpand ξ, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ν.sum_eq_one, mul_one]
  have hSumNN : 0 ≤ ∑ ξ : Ξ, ν.w ξ * f ξ :=
    Finset.sum_nonneg fun ξ _ => mul_nonneg (ν.nonneg ξ) (hf ξ)
  have hSqrtSq : Real.sqrt (∑ ξ : Ξ, ν.w ξ * f ξ) ^ 2 = ∑ ξ : Ξ, ν.w ξ * f ξ :=
    Real.sq_sqrt hSumNN
  have hJen := finDist_sum_sqrt_le_sqrt_sum ν f hf
  have h2ab : 0 ≤ 2 * a * b := by positivity
  have hCross := mul_le_mul_of_nonneg_left hJen h2ab
  nlinarith [hSqrtSq, hCross]

/-- Exact `n`-step stochastic tree expected squared tracking error `E[‖w_{t+n} - w*_{t+n}‖₂²]`
starting from iterate `w` at step `t` under time-indexed moving targets `wStar`, gradients
`gradAt`, and finite-support stochastic noise kernels `ν`, `noise`. -/
noncomputable def sgdTreeSqErr {d : ℕ} {Ξ : Type} [Fintype Ξ]
    (gradAt : ℕ → (Fin d → ℝ) → (Fin d → ℝ))
    (wStar : ℕ → (Fin d → ℝ)) (η : ℝ)
    (ν : ℕ → ProbabilityCore.FinDist Ξ)
    (noise : ℕ → Ξ → (Fin d → ℝ))
    (t : ℕ) (w : Fin d → ℝ) : ℕ → ℝ
  | 0 => eucSqNorm (w - wStar t)
  | n + 1 =>
      ∑ ξ : Ξ, (ν t).w ξ *
        sgdTreeSqErr gradAt wStar η ν noise (t + 1)
          (noisyGradStep (gradAt t) η w (noise t ξ)) n

theorem sgdTreeSqErr_nonneg {d : ℕ} {Ξ : Type} [Fintype Ξ]
    (gradAt : ℕ → (Fin d → ℝ) → (Fin d → ℝ))
    (wStar : ℕ → (Fin d → ℝ)) (η : ℝ)
    (ν : ℕ → ProbabilityCore.FinDist Ξ)
    (noise : ℕ → Ξ → (Fin d → ℝ)) :
    ∀ (n t : ℕ) (w : Fin d → ℝ),
      0 ≤ sgdTreeSqErr gradAt wStar η ν noise t w n
  | 0, t, w => eucSqNorm_nonneg (w - wStar t)
  | n + 1, t, _ =>
      Finset.sum_nonneg fun ξ _ =>
        mul_nonneg ((ν t).nonneg ξ) (sgdTreeSqErr_nonneg gradAt wStar η ν noise n (t + 1) _)

/-- **True Multi-Step Iterated Stochastic RMS Tracking Recursion (`stochastic_rms_multistep_recursion`):**
For ANY horizon `n : ℕ` and ANY sequence of `μ`-`L` star-cocoercive moving targets with drift
`≤ δ_drift` and zero-mean bounded-variance (`≤ σ²`) stochastic noise, the full `n`-step expected
RMS error obeys the exact geometric contraction bound
`√(E[‖w_{t+n} - w*_{t+n}‖₂²]) ≤ qⁿ ‖w - w*_t‖₂ + (∑_{k < n} qᵏ) * (η σ + δ_drift)`. -/
theorem stochastic_rms_multistep_recursion {d : ℕ} {Ξ : Type} [Fintype Ξ]
    {μ L η σ δ_drift : ℝ} (hμL : μ ≤ L) (hη : 0 ≤ η) (hσ : 0 ≤ σ) (hδ : 0 ≤ δ_drift)
    (gradAt : ℕ → (Fin d → ℝ) → (Fin d → ℝ))
    (wStar : ℕ → (Fin d → ℝ))
    (ν : ℕ → ProbabilityCore.FinDist Ξ)
    (noise : ℕ → Ξ → (Fin d → ℝ))
    (hcoco : ∀ t, IsMuLCocoercive μ L (gradAt t) (wStar t))
    (hmean : ∀ t, ∑ ξ : Ξ, (ν t).w ξ • noise t ξ = 0)
    (hvar : ∀ t, ∑ ξ : Ξ, (ν t).w ξ * eucSqNorm (noise t ξ) ≤ σ ^ 2)
    (hdrift : ∀ t, eucNorm (wStar (t + 1) - wStar t) ≤ δ_drift) :
    ∀ (n t : ℕ) (w : Fin d → ℝ),
      Real.sqrt (sgdTreeSqErr gradAt wStar η ν noise t w n) ≤
        contractRate μ L η ^ n * eucNorm (w - wStar t) +
          (∑ k ∈ Finset.range n, contractRate μ L η ^ k) * (η * σ + δ_drift)
  | 0, t, w => by
      simp [sgdTreeSqErr, eucNorm]
  | n + 1, t, w => by
      let q : ℝ := contractRate μ L η
      have hq_nn : 0 ≤ q := contractRate_nonneg μ L η
      let c : ℝ := (∑ k ∈ Finset.range n, q ^ k) * (η * σ + δ_drift)
      have hc_nn : 0 ≤ c :=
        mul_nonneg (Finset.sum_nonneg fun k _ => pow_nonneg hq_nn k)
          (add_nonneg (mul_nonneg hη hσ) hδ)
      have hqn_nn : 0 ≤ q ^ n := pow_nonneg hq_nn n
      have hChild : ∀ ξ : Ξ,
          sgdTreeSqErr gradAt wStar η ν noise (t + 1)
            (noisyGradStep (gradAt t) η w (noise t ξ)) n ≤
          (q ^ n * Real.sqrt (eucSqNorm
              (noisyGradStep (gradAt t) η w (noise t ξ) - wStar (t + 1))) + c) ^ 2 := by
        intro ξ
        have ih := stochastic_rms_multistep_recursion hμL hη hσ hδ
          gradAt wStar ν noise hcoco hmean hvar hdrift n (t + 1)
          (noisyGradStep (gradAt t) η w (noise t ξ))
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ih 2
        rw [Real.sq_sqrt (sgdTreeSqErr_nonneg gradAt wStar η ν noise n (t + 1) _)] at hsq
        exact hsq
      have hStep1 :
          sgdTreeSqErr gradAt wStar η ν noise t w (n + 1) ≤
            (q ^ n * Real.sqrt (∑ ξ : Ξ, (ν t).w ξ *
                eucSqNorm (noisyGradStep (gradAt t) η w (noise t ξ) - wStar (t + 1))) + c) ^ 2 := by
        calc sgdTreeSqErr gradAt wStar η ν noise t w (n + 1)
            = ∑ ξ : Ξ, (ν t).w ξ *
                sgdTreeSqErr gradAt wStar η ν noise (t + 1)
                  (noisyGradStep (gradAt t) η w (noise t ξ)) n := rfl
          _ ≤ ∑ ξ : Ξ, (ν t).w ξ *
                (q ^ n * Real.sqrt (eucSqNorm
                  (noisyGradStep (gradAt t) η w (noise t ξ) - wStar (t + 1))) + c) ^ 2 :=
              Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left (hChild ξ) ((ν t).nonneg ξ)
          _ ≤ (q ^ n * Real.sqrt (∑ ξ : Ξ, (ν t).w ξ *
                  eucSqNorm (noisyGradStep (gradAt t) η w (noise t ξ) - wStar (t + 1))) + c) ^ 2 :=
              finDist_affine_sqrt_sq_le (ν t)
                (fun ξ => eucSqNorm (noisyGradStep (gradAt t) η w (noise t ξ) - wStar (t + 1)))
                (fun ξ => eucSqNorm_nonneg _) hqn_nn hc_nn
      have hRhsNN : 0 ≤ q ^ n * Real.sqrt (∑ ξ : Ξ, (ν t).w ξ *
          eucSqNorm (noisyGradStep (gradAt t) η w (noise t ξ) - wStar (t + 1))) + c :=
        add_nonneg (mul_nonneg hqn_nn (Real.sqrt_nonneg _)) hc_nn
      have hRoot :
          Real.sqrt (sgdTreeSqErr gradAt wStar η ν noise t w (n + 1)) ≤
            q ^ n * Real.sqrt (∑ ξ : Ξ, (ν t).w ξ *
              eucSqNorm (noisyGradStep (gradAt t) η w (noise t ξ) - wStar (t + 1))) + c := by
        have h := Real.sqrt_le_sqrt hStep1
        rwa [Real.sqrt_sq hRhsNN] at h
      have hOne := stochastic_rms_linear_step (w := w) hμL hη hσ hδ
        (hcoco t) (ν t) (noise t) (hmean t) (hvar t) (hdrift t)
      have hMul := mul_le_mul_of_nonneg_left hOne hqn_nn
      have hGeom : q ^ (n + 1) * eucNorm (w - wStar t) +
          (∑ k ∈ Finset.range (n + 1), q ^ k) * (η * σ + δ_drift) =
          q ^ n * (q * eucNorm (w - wStar t) + η * σ + δ_drift) + c := by
        rw [Finset.sum_range_succ, pow_succ]
        dsimp only [c]
        ring
      linarith

/-- **Multi-Step Horizon-Uniform Stochastic RMS Ball Invariance
(`stochastic_rms_multistep_ball_invariant`):**
Upgrades one-step `stochastic_rms_ball_invariant` to ALL horizons `T : ℕ`: whenever
`‖w₀ - w*₀‖₂ ≤ R` and `contractRate μ L η * R + η * σ + δ_drift ≤ R`, the full iterated
stochastic trajectory satisfies `√(E[‖w_T - w*_T‖₂²]) ≤ R` at EVERY time `T : ℕ`. -/
theorem stochastic_rms_multistep_ball_invariant {d : ℕ} {Ξ : Type} [Fintype Ξ]
    {μ L η σ δ_drift R : ℝ} (hμL : μ ≤ L) (hη : 0 ≤ η) (hσ : 0 ≤ σ) (hδ : 0 ≤ δ_drift)
    (gradAt : ℕ → (Fin d → ℝ) → (Fin d → ℝ))
    (wStar : ℕ → (Fin d → ℝ))
    (ν : ℕ → ProbabilityCore.FinDist Ξ)
    (noise : ℕ → Ξ → (Fin d → ℝ))
    (hcoco : ∀ t, IsMuLCocoercive μ L (gradAt t) (wStar t))
    (hmean : ∀ t, ∑ ξ : Ξ, (ν t).w ξ • noise t ξ = 0)
    (hvar : ∀ t, ∑ ξ : Ξ, (ν t).w ξ * eucSqNorm (noise t ξ) ≤ σ ^ 2)
    (hdrift : ∀ t, eucNorm (wStar (t + 1) - wStar t) ≤ δ_drift)
    {w₀ : Fin d → ℝ} (hinit : eucNorm (w₀ - wStar 0) ≤ R)
    (hball : contractRate μ L η * R + η * σ + δ_drift ≤ R) (T : ℕ) :
    Real.sqrt (sgdTreeSqErr gradAt wStar η ν noise 0 w₀ T) ≤ R := by
  let q : ℝ := contractRate μ L η
  have hq_nn : 0 ≤ q := contractRate_nonneg μ L η
  have hRec := stochastic_rms_multistep_recursion hμL hη hσ hδ
    gradAt wStar ν noise hcoco hmean hvar hdrift T 0 w₀
  have hGeomLe : ∀ n : ℕ, q ^ n * R + (∑ k ∈ Finset.range n, q ^ k) * (η * σ + δ_drift) ≤ R := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hstep : q ^ k * (q * R + (η * σ + δ_drift)) ≤ q ^ k * R :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hq_nn k)
      linarith
  have hMulInit : q ^ T * eucNorm (w₀ - wStar 0) ≤ q ^ T * R :=
    mul_le_mul_of_nonneg_left hinit (pow_nonneg hq_nn T)
  linarith [hGeomLe T]

end ConstructiveSynthesis.SGDTracking
