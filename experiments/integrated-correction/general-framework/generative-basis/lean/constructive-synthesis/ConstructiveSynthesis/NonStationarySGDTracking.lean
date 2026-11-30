import Becoming.Viability
import ObservationalFidelity
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
# Non-Stationary Moving-Target SGD Tracking, Viability Kernels, & Instability Walls (`ConstructiveSynthesis.SGDTracking`)

Wave 3B Pillar 5b, 28 November 2026. Formalized in Lean 4.30.0-rc2 over `ℝ` using an
explicit Euclidean inner product on `Fin d → ℝ` (avoiding Mathlib's default `ℓ_∞` sup norm on pi
types), `Mathlib.Data.Real.Sqrt`, finite-support noise laws (`ObservationalFidelity.FinDist`), and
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

/-! ## Part 1: Explicit Euclidean Inner Product & Norm on `Fin d → ℝ` -/

/-- Explicit Euclidean inner product on `Fin d → ℝ`. -/
def eucDot {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, x i * y i

/-- Squared Euclidean norm `∑ i, (x i)^2` on `Fin d → ℝ`. -/
def eucSqNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  eucDot x x

/-- Explicit Euclidean `ℓ₂` norm `√(∑ i, (x i)^2)` on `Fin d → ℝ`. -/
noncomputable def eucNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (eucSqNorm x)

theorem eucDot_comm {d : ℕ} (x y : Fin d → ℝ) :
    eucDot x y = eucDot y x := by
  unfold eucDot
  exact Finset.sum_congr rfl fun i _ => mul_comm (x i) (y i)

theorem eucDot_zero_left {d : ℕ} (y : Fin d → ℝ) :
    eucDot 0 y = 0 := by
  simp [eucDot]

theorem eucDot_zero_right {d : ℕ} (x : Fin d → ℝ) :
    eucDot x 0 = 0 := by
  simp [eucDot]

theorem eucDot_add_left {d : ℕ} (x y z : Fin d → ℝ) :
    eucDot (x + y) z = eucDot x z + eucDot y z := by
  unfold eucDot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [add_mul]

theorem eucDot_add_right {d : ℕ} (x y z : Fin d → ℝ) :
    eucDot x (y + z) = eucDot x y + eucDot x z := by
  rw [eucDot_comm, eucDot_add_left, eucDot_comm y x, eucDot_comm z x]

theorem eucDot_sub_left {d : ℕ} (x y z : Fin d → ℝ) :
    eucDot (x - y) z = eucDot x z - eucDot y z := by
  unfold eucDot
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sub_mul]

theorem eucDot_sub_right {d : ℕ} (x y z : Fin d → ℝ) :
    eucDot x (y - z) = eucDot x y - eucDot x z := by
  rw [eucDot_comm, eucDot_sub_left, eucDot_comm y x, eucDot_comm z x]

theorem eucDot_neg_left {d : ℕ} (x y : Fin d → ℝ) :
    eucDot (-x) y = -eucDot x y := by
  unfold eucDot
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

theorem eucDot_neg_right {d : ℕ} (x y : Fin d → ℝ) :
    eucDot x (-y) = -eucDot x y := by
  rw [eucDot_comm, eucDot_neg_left, eucDot_comm]

theorem eucDot_smul_left {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    eucDot (c • x) y = c * eucDot x y := by
  unfold eucDot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_assoc]

theorem eucDot_smul_right {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    eucDot x (c • y) = c * eucDot x y := by
  rw [eucDot_comm, eucDot_smul_left, eucDot_comm]

theorem eucSqNorm_nonneg {d : ℕ} (x : Fin d → ℝ) :
    0 ≤ eucSqNorm x := by
  unfold eucSqNorm eucDot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem eucSqNorm_zero {d : ℕ} :
    eucSqNorm (0 : Fin d → ℝ) = 0 := by
  simp [eucSqNorm, eucDot]

theorem eucSqNorm_neg {d : ℕ} (x : Fin d → ℝ) :
    eucSqNorm (-x) = eucSqNorm x := by
  unfold eucSqNorm
  rw [eucDot_neg_left, eucDot_neg_right, neg_neg]

theorem eucSqNorm_eq_zero_iff {d : ℕ} (x : Fin d → ℝ) :
    eucSqNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold eucSqNorm eucDot at h
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (x i)).mp h
    funext i
    exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))
  · rintro rfl
    exact eucSqNorm_zero

theorem eucSqNorm_add {d : ℕ} (x y : Fin d → ℝ) :
    eucSqNorm (x + y) = eucSqNorm x + 2 * eucDot x y + eucSqNorm y := by
  unfold eucSqNorm
  rw [eucDot_add_left, eucDot_add_right, eucDot_add_right, eucDot_comm y x]
  ring

theorem eucSqNorm_sub {d : ℕ} (x y : Fin d → ℝ) :
    eucSqNorm (x - y) = eucSqNorm x - 2 * eucDot x y + eucSqNorm y := by
  unfold eucSqNorm
  rw [eucDot_sub_left, eucDot_sub_right, eucDot_sub_right, eucDot_comm y x]
  ring

theorem eucSqNorm_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    eucSqNorm (c • x) = c ^ 2 * eucSqNorm x := by
  unfold eucSqNorm
  rw [eucDot_smul_left, eucDot_smul_right]
  ring

theorem eucNorm_nonneg {d : ℕ} (x : Fin d → ℝ) :
    0 ≤ eucNorm x :=
  Real.sqrt_nonneg _

theorem eucNorm_sq {d : ℕ} (x : Fin d → ℝ) :
    (eucNorm x) ^ 2 = eucSqNorm x :=
  Real.sq_sqrt (eucSqNorm_nonneg x)

theorem eucNorm_zero {d : ℕ} :
    eucNorm (0 : Fin d → ℝ) = 0 := by
  simp [eucNorm, eucSqNorm_zero]

theorem eucNorm_neg {d : ℕ} (x : Fin d → ℝ) :
    eucNorm (-x) = eucNorm x := by
  simp [eucNorm, eucSqNorm_neg]

theorem eucNorm_sub_comm {d : ℕ} (x y : Fin d → ℝ) :
    eucNorm (x - y) = eucNorm (y - x) := by
  have h : x - y = -(y - x) := by
    funext i
    simp only [Pi.sub_apply, Pi.neg_apply]
    ring
  rw [h, eucNorm_neg]

theorem eucNorm_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    eucNorm (c • x) = |c| * eucNorm x := by
  unfold eucNorm
  rw [eucSqNorm_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem eucNorm_eq_zero_iff {d : ℕ} (x : Fin d → ℝ) :
    eucNorm x = 0 ↔ x = 0 := by
  unfold eucNorm
  rw [Real.sqrt_eq_zero (eucSqNorm_nonneg x)]
  exact eucSqNorm_eq_zero_iff x

theorem eucNorm_pos_of_ne_zero {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) :
    0 < eucNorm x :=
  lt_of_le_of_ne (eucNorm_nonneg x) fun h => hx ((eucNorm_eq_zero_iff x).mp h.symm)

theorem eucNorm_fin1 (x : Fin 1 → ℝ) :
    eucNorm x = |x 0| := by
  unfold eucNorm eucSqNorm eucDot
  simp [← sq, Real.sqrt_sq_eq_abs]

/-- Quadratic-discriminant form of Cauchy–Schwarz: `(eucDot x y)^2 ≤ eucSqNorm x * eucSqNorm y`. -/
theorem eucDot_sq_le_mul_eucSqNorm {d : ℕ} (x y : Fin d → ℝ) :
    (eucDot x y) ^ 2 ≤ eucSqNorm x * eucSqNorm y := by
  rcases eq_or_lt_of_le (eucSqNorm_nonneg y) with hy0 | hypos
  · have hy : y = 0 := (eucSqNorm_eq_zero_iff y).mp hy0.symm
    rw [hy, eucDot_zero_right, eucSqNorm_zero]
    norm_num
  · let t : ℝ := -(eucDot x y) / eucSqNorm y
    have hnn : 0 ≤ eucSqNorm (x + t • y) := eucSqNorm_nonneg (x + t • y)
    rw [eucSqNorm_add, eucDot_smul_right, eucSqNorm_smul] at hnn
    have hmul : 0 ≤ eucSqNorm y *
        (eucSqNorm x + 2 * (t * eucDot x y) + t ^ 2 * eucSqNorm y) :=
      mul_nonneg hypos.le hnn
    have halg : eucSqNorm y *
        (eucSqNorm x + 2 * (t * eucDot x y) + t ^ 2 * eucSqNorm y) =
        eucSqNorm x * eucSqNorm y - (eucDot x y) ^ 2 := by
      simp only [t]
      field_simp [hypos.ne']
      ring
    linarith

/-- **Euclidean Cauchy–Schwarz inequality:** `|eucDot x y| ≤ eucNorm x * eucNorm y`. -/
theorem abs_eucDot_le_mul_eucNorm {d : ℕ} (x y : Fin d → ℝ) :
    |eucDot x y| ≤ eucNorm x * eucNorm y := by
  have hsq := eucDot_sq_le_mul_eucSqNorm x y
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (eucSqNorm_nonneg x)] at hsqrt
  exact hsqrt

theorem eucDot_le_mul_eucNorm {d : ℕ} (x y : Fin d → ℝ) :
    eucDot x y ≤ eucNorm x * eucNorm y :=
  le_trans (le_abs_self (eucDot x y)) (abs_eucDot_le_mul_eucNorm x y)

/-- **Euclidean triangle inequality:** `eucNorm (x + y) ≤ eucNorm x + eucNorm y`. -/
theorem eucNorm_add_le {d : ℕ} (x y : Fin d → ℝ) :
    eucNorm (x + y) ≤ eucNorm x + eucNorm y := by
  have hsum_nn : 0 ≤ eucNorm x + eucNorm y := add_nonneg (eucNorm_nonneg x) (eucNorm_nonneg y)
  have hsq : eucSqNorm (x + y) ≤ (eucNorm x + eucNorm y) ^ 2 := by
    rw [eucSqNorm_add]
    have hcs := eucDot_le_mul_eucNorm x y
    have hx := eucNorm_sq x
    have hy := eucNorm_sq y
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hsum_nn] at hsqrt
  exact hsqrt

/-- Subtraction form of the Euclidean triangle inequality. -/
theorem eucNorm_sub_le {d : ℕ} (x y : Fin d → ℝ) :
    eucNorm (x - y) ≤ eucNorm x + eucNorm y := by
  have h : x - y = x + (-y) := sub_eq_add_neg x y
  rw [h, ← eucNorm_neg y]
  exact eucNorm_add_le x (-y)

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
    (ν : ObservationalFidelity.FinDist Ξ) (noise : Ξ → (Fin d → ℝ))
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
    (ν : ObservationalFidelity.FinDist Ξ) (noise : Ξ → (Fin d → ℝ))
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
    (ν : ObservationalFidelity.FinDist Ξ) (noise : Ξ → (Fin d → ℝ))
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
    (ν : ObservationalFidelity.FinDist Ξ) (noise : Ξ → (Fin d → ℝ))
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

/-! ## Part 4: Sharp Overshoot Instability Wall (`η > 2 / L`) & Drift-Ceiling Escape Wall -/

/-- Exact 1D quadratic gradient `κ • (w - wStar)`. -/
def quad1DGrad (κ : ℝ) (wStar w : Fin 1 → ℝ) : Fin 1 → ℝ :=
  κ • (w - wStar)

/-- Every 1D quadratic with curvature `κ ∈ [μ, L]` satisfies `IsMuLCocoercive μ L`. -/
theorem quad1DGrad_cocoercive {μ κ L : ℝ} (hμκ : μ ≤ κ) (hκL : κ ≤ L) (wStar : Fin 1 → ℝ) :
    IsMuLCocoercive μ L (quad1DGrad κ wStar) wStar := by
  intro w
  have hrew : quad1DGrad κ wStar w - ((L + μ) / 2) • (w - wStar) =
      (κ - (L + μ) / 2) • (w - wStar) := by
    funext i
    simp only [quad1DGrad, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hrew, eucNorm_smul]
  have habs : |κ - (L + μ) / 2| ≤ (L - μ) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact mul_le_mul_of_nonneg_right habs (eucNorm_nonneg _)

/-- Exact deterministic gradient descent iteration. -/
noncomputable def iterGradStep {d : ℕ} (grad : (Fin d → ℝ) → (Fin d → ℝ)) (η : ℝ)
    (w₀ : Fin d → ℝ) (t : ℕ) : Fin d → ℝ :=
  Nat.rec w₀ (fun _ w => w - η • grad w) t

/-- Exact closed-form error trajectory on the 1D quadratic `quad1DGrad L wStar`. -/
theorem iterGradStep_quad1D_sub (L η : ℝ) (w₀ wStar : Fin 1 → ℝ) :
    ∀ t : ℕ, iterGradStep (quad1DGrad L wStar) η w₀ t - wStar =
      (1 - η * L) ^ t • (w₀ - wStar)
  | 0 => by simp [iterGradStep]
  | t + 1 => by
    have hih := iterGradStep_quad1D_sub L η w₀ wStar t
    funext i
    have hi := congrFun hih i
    simp only [iterGradStep, quad1DGrad, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [pow_succ]
    linear_combination (1 - η * L) * hi

/-- Exact Euclidean error identity `‖w_t - wStar‖₂ = |1 - η * L|^t * ‖w₀ - wStar‖₂`. -/
theorem eucNorm_iterGradStep_quad1D (L η : ℝ) (w₀ wStar : Fin 1 → ℝ) (t : ℕ) :
    eucNorm (iterGradStep (quad1DGrad L wStar) η w₀ t - wStar) =
      |1 - η * L| ^ t * eucNorm (w₀ - wStar) := by
  rw [iterGradStep_quad1D_sub, eucNorm_smul, abs_pow]

/-- Elementary Bernoulli lower bound `1 + t * c ≤ (1 + c)^t` for `0 ≤ c`. -/
theorem bernoulli_pow_ge : ∀ (t : ℕ) {c : ℝ}, 0 ≤ c → 1 + (t : ℝ) * c ≤ (1 + c) ^ t
  | 0, _, _ => by simp
  | t + 1, c, hc => by
    have hih := bernoulli_pow_ge t hc
    have hmul : (1 + (t : ℝ) * c) * (1 + c) ≤ (1 + c) ^ t * (1 + c) :=
      mul_le_mul_of_nonneg_right hih (by linarith)
    have hquad : 1 + ((t + 1 : ℕ) : ℝ) * c ≤ (1 + (t : ℝ) * c) * (1 + c) := by
      push_cast
      have htc : 0 ≤ (t : ℝ) * c ^ 2 := mul_nonneg (Nat.cast_nonneg t) (sq_nonneg c)
      nlinarith
    rw [pow_succ]
    linarith

/-- **Sharp Overshoot Instability Wall (`η > 2 / L`):**
    On the 1D `L`-quadratic (which satisfies `IsMuLCocoercive L L`), for EVERY step size
    `η > 2 / L` and EVERY nontrivial start `w₀ ≠ wStar`:
    1. `eucNorm (w_t - wStar) = |1 - η * L|^t * eucNorm (w₀ - wStar)` at every `t`,
    2. the error grows strictly at every step, and
    3. the error exceeds EVERY finite radius `R : ℝ` in finitely many steps. -/
theorem sgd_overshoot_diverges_wall {L η : ℝ} (hL : 0 < L) (hη : 2 / L < η)
    {w₀ wStar : Fin 1 → ℝ} (hne : w₀ ≠ wStar) :
    IsMuLCocoercive L L (quad1DGrad L wStar) wStar ∧
    (∀ t : ℕ, eucNorm (iterGradStep (quad1DGrad L wStar) η w₀ t - wStar) =
      |1 - η * L| ^ t * eucNorm (w₀ - wStar)) ∧
    (∀ t : ℕ, eucNorm (iterGradStep (quad1DGrad L wStar) η w₀ t - wStar) <
      eucNorm (iterGradStep (quad1DGrad L wStar) η w₀ (t + 1) - wStar)) ∧
    (∀ R : ℝ, ∃ t : ℕ, R < eucNorm (iterGradStep (quad1DGrad L wStar) η w₀ t - wStar)) := by
  have hcoco : IsMuLCocoercive L L (quad1DGrad L wStar) wStar :=
    quad1DGrad_cocoercive le_rfl le_rfl wStar
  have hηL : 2 < η * L := (div_lt_iff₀ hL).mp hη
  have hamp : 1 < |1 - η * L| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have he0 : 0 < eucNorm (w₀ - wStar) :=
    eucNorm_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hstrict : ∀ t : ℕ,
      eucNorm (iterGradStep (quad1DGrad L wStar) η w₀ t - wStar) <
        eucNorm (iterGradStep (quad1DGrad L wStar) η w₀ (t + 1) - wStar) := by
    intro t
    rw [eucNorm_iterGradStep_quad1D, eucNorm_iterGradStep_quad1D, pow_succ]
    have hpow : 0 < |1 - η * L| ^ t := pow_pos (by linarith) t
    have hmul : |1 - η * L| ^ t * 1 < |1 - η * L| ^ t * |1 - η * L| :=
      mul_lt_mul_of_pos_left hamp hpow
    rw [mul_one] at hmul
    exact mul_lt_mul_of_pos_right hmul he0
  have hdiv : ∀ R : ℝ, ∃ t : ℕ,
      R < eucNorm (iterGradStep (quad1DGrad L wStar) η w₀ t - wStar) := by
    intro R
    set c : ℝ := |1 - η * L| - 1
    have hc : 0 < c := by linarith
    obtain ⟨t, ht⟩ := exists_nat_gt (R / (eucNorm (w₀ - wStar) * c))
    refine ⟨t, ?_⟩
    rw [eucNorm_iterGradStep_quad1D]
    have hbern : 1 + (t : ℝ) * c ≤ |1 - η * L| ^ t := by
      have h1 : 1 + c = |1 - η * L| := by ring
      simpa [h1] using bernoulli_pow_ge t hc.le
    have hpos : 0 < eucNorm (w₀ - wStar) * c := mul_pos he0 hc
    have hRlt : R < (t : ℝ) * (eucNorm (w₀ - wStar) * c) := (div_lt_iff₀ hpos).mp ht
    have hbound : (1 + (t : ℝ) * c) * eucNorm (w₀ - wStar) ≤
        |1 - η * L| ^ t * eucNorm (w₀ - wStar) :=
      mul_le_mul_of_nonneg_right hbern he0.le
    nlinarith
  exact ⟨hcoco, eucNorm_iterGradStep_quad1D L η w₀ wStar, hstrict, hdiv⟩

/-- **Exact Sharpness of the One-Step Moving-Target Tracking Bound:**
    For every `μ ≤ L`, `0 ≤ η`, `0 ≤ R`, `0 ≤ b_noise`, `0 ≤ δ_drift`, there exists a
    `IsMuLCocoercive μ L` 1D quadratic gradient family, boundary state `(w₀, wStar₀)` with
    `eucNorm (w₀ - wStar₀) = R`, and admissible disturbance `(noise, drift)` attaining exact
    equality `eucNorm (w₁ - wStar₁) = contractRate μ L η * R + η * b_noise + δ_drift`. -/
theorem moving_target_tracking_bound_sharp {μ L η R b_noise δ_drift : ℝ}
    (hμL : μ ≤ L) (hη : 0 ≤ η) (hR : 0 ≤ R) (hb : 0 ≤ b_noise) (hδ : 0 ≤ δ_drift) :
    ∃ (gradAt : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (w₀ wStar₀ noise drift : Fin 1 → ℝ),
      (∀ wStar, IsMuLCocoercive μ L (gradAt wStar) wStar) ∧
      eucNorm (w₀ - wStar₀) = R ∧
      eucNorm noise = b_noise ∧
      eucNorm drift = δ_drift ∧
      eucNorm (noisyGradStep (gradAt wStar₀) η w₀ noise - (wStar₀ + drift)) =
        contractRate μ L η * R + η * b_noise + δ_drift := by
  let κ : ℝ := if |1 - η * L| ≤ |1 - η * μ| then μ else L
  have hκ_bounds : μ ≤ κ ∧ κ ≤ L := by
    dsimp only [κ]
    split_ifs
    · exact ⟨le_rfl, hμL⟩
    · exact ⟨hμL, le_rfl⟩
  have hκ_rate : |1 - η * κ| = contractRate μ L η := by
    dsimp only [κ, contractRate]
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
  let gradAt : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := quad1DGrad κ
  let w₀ : Fin 1 → ℝ := fun _ => R
  let wStar₀ : Fin 1 → ℝ := fun _ => 0
  let noise : Fin 1 → ℝ := fun _ => (-sgn) * b_noise
  let drift : Fin 1 → ℝ := fun _ => (-sgn) * δ_drift
  refine ⟨gradAt, w₀, wStar₀, noise, drift,
    fun wStar => quad1DGrad_cocoercive hκ_bounds.1 hκ_bounds.2 wStar, ?_, ?_, ?_, ?_⟩
  · rw [eucNorm_fin1]
    simp [w₀, wStar₀, abs_of_nonneg hR]
  · rw [eucNorm_fin1]
    simp [noise, abs_mul, abs_neg, hsgn_abs, abs_of_nonneg hb]
  · rw [eucNorm_fin1]
    simp [drift, abs_mul, abs_neg, hsgn_abs, abs_of_nonneg hδ]
  · rw [eucNorm_fin1]
    have hval : (noisyGradStep (gradAt wStar₀) η w₀ noise - (wStar₀ + drift)) 0 =
        sgn * (contractRate μ L η * R + η * b_noise + δ_drift) := by
      simp only [noisyGradStep, gradAt, quad1DGrad, w₀, wStar₀, noise, drift,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hκ_rate]
      linear_combination R * hsgn_mul
    rw [hval, abs_mul, hsgn_abs, one_mul]
    have hnn : 0 ≤ contractRate μ L η * R + η * b_noise + δ_drift :=
      add_nonneg (add_nonneg (mul_nonneg (contractRate_nonneg μ L η) hR) (mul_nonneg hη hb)) hδ
    exact abs_of_nonneg hnn

/-- **Drift-Ceiling Escape Wall:**
    Whenever the tracking-ball inequality fails (`R < contractRate μ L η * R + η * b_noise + δ_drift`),
    there exists a `IsMuLCocoercive μ L` gradient family and a state `s₀` inside `trackingGuard R`
    that escapes `trackingGuard R` in `1` admissible step and therefore fails
    `Becoming.Viability.Kernel`. -/
theorem drift_exceeds_tracking_ball_wall {μ L η R b_noise δ_drift : ℝ}
    (hμL : μ ≤ L) (hη : 0 ≤ η) (hR : 0 ≤ R) (hb : 0 ≤ b_noise) (hδ : 0 ≤ δ_drift)
    (hexceed : R < contractRate μ L η * R + η * b_noise + δ_drift) :
    ∃ (gradAt : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (s₀ : (Fin 1 → ℝ) × (Fin 1 → ℝ)),
      (∀ wStar, IsMuLCocoercive μ L (gradAt wStar) wStar) ∧
      trackingGuard R s₀ ∧
      ¬ Becoming.Viability.Kernel
          (movingTargetProcess gradAt η b_noise δ_drift) (trackingGuard R) s₀ := by
  obtain ⟨gradAt, w₀, wStar₀, noise, drift, hcoco, hw0, hnoise, hdrift, heq⟩ :=
    moving_target_tracking_bound_sharp hμL hη hR hb hδ
  refine ⟨gradAt, (w₀, wStar₀), hcoco, ?_, ?_⟩
  · unfold trackingGuard
    exact le_of_eq hw0
  · intro hkern
    have hadm : admissibleDisturbance b_noise δ_drift (noise, drift) :=
      ⟨le_of_eq hnoise, le_of_eq hdrift⟩
    have hstep :
        (movingTargetProcess gradAt η b_noise δ_drift).step
          (w₀, wStar₀) (noise, drift)
          (movingTargetLaw gradAt η (w₀, wStar₀) (noise, drift)) :=
      ⟨hadm, rfl⟩
    have hreach :
        Becoming.Reach (movingTargetProcess gradAt η b_noise δ_drift)
          (w₀, wStar₀) (movingTargetLaw gradAt η (w₀, wStar₀) (noise, drift)) :=
      Becoming.Reach.of_step hstep
    have hguard := hkern _ hreach
    unfold trackingGuard movingTargetLaw at hguard
    linarith

/-- Specialized pure-drift escape wall (`b_noise = 0`): whenever `R < contractRate μ L η * R + δ_drift`,
    an adverse-drift witness escapes `{eucNorm ≤ R}` in `1` step with exact error
    `contractRate μ L η * R + δ_drift > R`. -/
theorem pure_drift_exceeds_tracking_ball_wall {μ L η R δ_drift : ℝ}
    (hμL : μ ≤ L) (hη : 0 ≤ η) (hR : 0 ≤ R) (hδ : 0 ≤ δ_drift)
    (hexceed : R < contractRate μ L η * R + δ_drift) :
    ∃ (gradAt : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (s₀ : (Fin 1 → ℝ) × (Fin 1 → ℝ)),
      (∀ wStar, IsMuLCocoercive μ L (gradAt wStar) wStar) ∧
      trackingGuard R s₀ ∧
      ¬ Becoming.Viability.Kernel
          (movingTargetProcess gradAt η 0 δ_drift) (trackingGuard R) s₀ := by
  have hex : R < contractRate μ L η * R + η * 0 + δ_drift := by linarith
  exact drift_exceeds_tracking_ball_wall hμL hη hR le_rfl hδ hex

/-! ## Part 5: Track C Theorem C1 — Realizable Linear-Head OOD Subspace Freedom, Contrastive Learning & Tracking Sign Retention -/

/-- Orthogonality of a Euclidean vector `v` to every vector in a feature family `S`. -/
def IsOrthogonalTo {d : ℕ} (S : Set (Fin d → ℝ)) (v : Fin d → ℝ) : Prop :=
  ∀ u ∈ S, eucDot v u = 0

/-- Orthogonality to every generator in `S` forces zero inner product with every finite linear
    combination `∑ i ∈ idx, c i • u i` of elements of `S`. -/
theorem eucDot_finset_sum_zero {d : ℕ} {ι : Type*} (idx : Finset ι)
    (S : Set (Fin d → ℝ)) (u : ι → Fin d → ℝ) (c : ι → ℝ)
    (hu : ∀ i ∈ idx, u i ∈ S) {v : Fin d → ℝ} (hv : IsOrthogonalTo S v) :
    eucDot v (∑ i ∈ idx, c i • u i) = 0 := by
  unfold eucDot
  calc ∑ j : Fin d, v j * (∑ i ∈ idx, c i • u i) j
      = ∑ j : Fin d, ∑ i ∈ idx, c i * (v j * u i j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
    _ = ∑ i ∈ idx, ∑ j : Fin d, c i * (v j * u i j) := Finset.sum_comm
    _ = ∑ i ∈ idx, c i * eucDot v (u i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold eucDot
        exact (Finset.mul_sum _ _ _).symm
    _ = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [hv (u i) (hu i hi), mul_zero]

/-- **OOD Subspace Freedom Upper Bound (Track C1a):**
    For any test feature decomposed as `h = h_par + h_perp` where `h_par` lies in the span of
    training features `S` (so every `Δw ⊥ S` satisfies `eucDot Δw h_par = 0`), every norm-bounded
    orthogonal perturbation `‖Δw‖₂ ≤ B` changes the linear head score by at most `B * ‖h_perp‖₂`. -/
theorem linearHead_ood_freedom_upper {d : ℕ} (S : Set (Fin d → ℝ))
    (h h_par h_perp : Fin d → ℝ) (hDecomp : h = h_par + h_perp)
    (hSpan : ∀ Δw, IsOrthogonalTo S Δw → eucDot Δw h_par = 0)
    {B : ℝ} (Δw : Fin d → ℝ) (hNorm : eucNorm Δw ≤ B) (hOrth : IsOrthogonalTo S Δw) :
    |eucDot Δw h| ≤ B * eucNorm h_perp := by
  rw [hDecomp, eucDot_add_right, hSpan Δw hOrth, zero_add]
  exact le_trans (abs_eucDot_le_mul_eucNorm Δw h_perp)
    (mul_le_mul_of_nonneg_right hNorm (eucNorm_nonneg h_perp))

/-- **Exact Sharp Attainment of OOD Subspace Freedom (Track C1b):**
    When `h_perp` is orthogonal to `S` and `0 ≤ B`, there exists a norm-bounded orthogonal
    perturbation `Δw` (`‖Δw‖₂ ≤ B`, `Δw ⊥ S`, leaving every training feature in `S` unchanged)
    attaining exact extremal shift `eucDot Δw h = B * eucNorm h_perp`, while `-Δw` attains
    `-B * eucNorm h_perp`. -/
theorem linearHead_ood_freedom_attained {d : ℕ} (S : Set (Fin d → ℝ))
    (h h_par h_perp : Fin d → ℝ) (hDecomp : h = h_par + h_perp)
    (hSpan : ∀ Δw, IsOrthogonalTo S Δw → eucDot Δw h_par = 0)
    (hPerpOrth : IsOrthogonalTo S h_perp) {B : ℝ} (hB : 0 ≤ B) :
    ∃ Δw : Fin d → ℝ,
      eucNorm Δw ≤ B ∧
      IsOrthogonalTo S Δw ∧
      eucDot Δw h = B * eucNorm h_perp ∧
      eucDot (-Δw) h = -(B * eucNorm h_perp) := by
  by_cases h0 : h_perp = 0
  · refine ⟨0, by rw [eucNorm_zero]; exact hB, fun u _ => eucDot_zero_left u, ?_, ?_⟩
    · rw [h0, eucNorm_zero, mul_zero, eucDot_zero_left]
    · rw [eucDot_neg_left, h0, eucNorm_zero, mul_zero, eucDot_zero_left]
  · have hrpos : 0 < eucNorm h_perp := eucNorm_pos_of_ne_zero h0
    let Δw : Fin d → ℝ := (B / eucNorm h_perp) • h_perp
    have hcoeff_nn : 0 ≤ B / eucNorm h_perp := div_nonneg hB hrpos.le
    have hNormEq : eucNorm Δw = B := by
      dsimp only [Δw]
      rw [eucNorm_smul, abs_of_nonneg hcoeff_nn]
      exact div_mul_cancel₀ B hrpos.ne'
    have hOrth : IsOrthogonalTo S Δw := by
      intro u hu
      dsimp only [Δw]
      rw [eucDot_smul_left, hPerpOrth u hu, mul_zero]
    have hDot : eucDot Δw h = B * eucNorm h_perp := by
      rw [hDecomp, eucDot_add_right, hSpan Δw hOrth, zero_add]
      dsimp only [Δw]
      rw [eucDot_smul_left]
      change (B / eucNorm h_perp) * eucSqNorm h_perp = B * eucNorm h_perp
      rw [← eucNorm_sq h_perp]
      field_simp [hrpos.ne']
    refine ⟨Δw, le_of_eq hNormEq, hOrth, hDot, ?_⟩
    rw [eucDot_neg_left, hDot]

/-- **Exact Linear-Head OOD Pinning Criterion (Track C1c):**
    For any positive perturbation budget `0 < B`, the OOD score at `h = h_par + h_perp` is pinned
    by training agreement on `S` if and only if the orthogonal residual vanishes (`h_perp = 0`). -/
theorem linearHead_pinned_iff_zero_residual {d : ℕ} (S : Set (Fin d → ℝ))
    (h h_par h_perp : Fin d → ℝ) (hDecomp : h = h_par + h_perp)
    (hSpan : ∀ Δw, IsOrthogonalTo S Δw → eucDot Δw h_par = 0)
    (hPerpOrth : IsOrthogonalTo S h_perp) {B : ℝ} (hB : 0 < B) :
    (∀ Δw : Fin d → ℝ, eucNorm Δw ≤ B → IsOrthogonalTo S Δw → eucDot Δw h = 0) ↔
      h_perp = 0 := by
  constructor
  · intro hPin
    obtain ⟨Δw, hNorm, hOrth, hDot, _⟩ :=
      linearHead_ood_freedom_attained S h h_par h_perp hDecomp hSpan hPerpOrth hB.le
    have hZero : B * eucNorm h_perp = 0 := by
      rw [← hDot]
      exact hPin Δw hNorm hOrth
    have hr0 : eucNorm h_perp = 0 := (mul_eq_zero.mp hZero).resolve_left hB.ne'
    exact (eucNorm_eq_zero_iff h_perp).mp hr0
  · intro h0 Δw _ hOrth
    rw [hDecomp, h0, add_zero]
    exact hSpan Δw hOrth

/-- **1-Step Contrastive Gradient Learning & Orthogonal Control (Track C1d):**
    Updating a linear head `w' := w + η • (x_pos - x_neg)` increases the paired separation margin
    by exactly `η * ‖x_pos - x_neg‖₂²` (strictly positive whenever `η > 0` and `x_pos ≠ x_neg`)
    while leaving every orthogonal pair `u_pos - u_neg` unchanged. -/
theorem contrastive_step_margin_gain {d : ℕ} (w x_pos x_neg u_pos u_neg : Fin d → ℝ) (η : ℝ)
    (hOrth : eucDot (x_pos - x_neg) (u_pos - u_neg) = 0) :
    let w' : Fin d → ℝ := w + η • (x_pos - x_neg)
    (eucDot w' (x_pos - x_neg) - eucDot w (x_pos - x_neg) = η * eucSqNorm (x_pos - x_neg)) ∧
    (0 < η → x_pos ≠ x_neg → eucDot w (x_pos - x_neg) < eucDot w' (x_pos - x_neg)) ∧
    (eucDot w' (u_pos - u_neg) = eucDot w (u_pos - u_neg)) := by
  dsimp only
  have hGain : eucDot (w + η • (x_pos - x_neg)) (x_pos - x_neg) - eucDot w (x_pos - x_neg) =
      η * eucSqNorm (x_pos - x_neg) := by
    rw [eucDot_add_left, eucDot_smul_left]
    unfold eucSqNorm
    ring
  have hZero : eucDot (w + η • (x_pos - x_neg)) (u_pos - u_neg) = eucDot w (u_pos - u_neg) := by
    rw [eucDot_add_left, eucDot_smul_left, hOrth, mul_zero, add_zero]
  refine ⟨hGain, ?_, hZero⟩
  intro hη hne
  have hsqPos : 0 < eucSqNorm (x_pos - x_neg) := by
    have hnorm := eucNorm_pos_of_ne_zero (sub_ne_zero.mpr hne)
    rw [← eucNorm_sq (x_pos - x_neg)]
    exact sq_pos_of_pos hnorm
  have hprod : 0 < η * eucSqNorm (x_pos - x_neg) := mul_pos hη hsqPos
  linarith

/-- **Moving-Target SGD Tracking Certifies Eternal Score Sign Retention (Track C1e / Rule-9 Join):**
    Whenever `moving_target_sgd_certifies_kernel` holds at tracking radius `R`, and the moving
    reference head `wStar_t` maintains strict separation margin `eucNorm x * R < eucDot wStar_t x`
    along the trajectory, the online tracked head `w_t` strictly preserves positive score
    `0 < eucDot w_t x` at every time `t : ℕ` under every admissible disturbance sequence. -/
theorem moving_target_sgd_preserves_score_sign {d : ℕ}
    {μ L η b_noise δ_drift R : ℝ}
    (hμL : μ ≤ L) (hη : 0 ≤ η)
    (gradAt : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (hcoco : ∀ wStar, IsMuLCocoercive μ L (gradAt wStar) wStar)
    (hball : contractRate μ L η * R + (η * b_noise + δ_drift) ≤ R)
    (s₀ : (Fin d → ℝ) × (Fin d → ℝ)) (hs₀ : trackingGuard R s₀)
    (dist : ℕ → (Fin d → ℝ) × (Fin d → ℝ))
    (hadm : ∀ t, admissibleDisturbance b_noise δ_drift (dist t))
    (x : Fin d → ℝ)
    (hMargin : ∀ t : ℕ,
      eucNorm x * R <
        eucDot (Becoming.Viability.history (movingTargetLaw gradAt η) s₀ dist t).2 x) :
    ∀ t : ℕ,
      0 < eucDot (Becoming.Viability.history (movingTargetLaw gradAt η) s₀ dist t).1 x := by
  have hTrack :=
    (moving_target_sgd_certifies_kernel hμL hη gradAt hcoco hball).2.2 s₀ hs₀ dist hadm
  intro t
  set st := Becoming.Viability.history (movingTargetLaw gradAt η) s₀ dist t
  have hErr : eucNorm (st.1 - st.2) ≤ R := hTrack t
  have hDiff : eucDot st.1 x - eucDot st.2 x = eucDot (st.1 - st.2) x :=
    (eucDot_sub_left st.1 st.2 x).symm
  have hCS : |eucDot (st.1 - st.2) x| ≤ eucNorm (st.1 - st.2) * eucNorm x :=
    abs_eucDot_le_mul_eucNorm (st.1 - st.2) x
  have hBound : eucNorm (st.1 - st.2) * eucNorm x ≤ R * eucNorm x :=
    mul_le_mul_of_nonneg_right hErr (eucNorm_nonneg x)
  have hLower : -(R * eucNorm x) ≤ eucDot (st.1 - st.2) x := by
    have hneg := (abs_le.mp hCS).1
    linarith
  have hMarg := hMargin t
  linarith

end ConstructiveSynthesis.SGDTracking
