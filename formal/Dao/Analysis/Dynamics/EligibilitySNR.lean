import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# What a local eligibility state can recover from delayed scalar feedback

**Main theorem.** `snrLe`: for any delay profile `p`, filter `h`, and positive noise factor `D`, the update signal-to-noise ratio is bounded above by `(∑ i, p i ^ 2) / D`, attained by the matched filter.

A site perturbs its own parameter at every tick. The perturbations are
independent across ticks. A scalar outcome arrives later and is broadcast to
every site. Its dependence on the perturbation made `k` ticks earlier has
weight `p k`. The site keeps a linear trace `e = ∑ k, h k * ξ (t - k)` of its
own past perturbations and updates by `outcome * e`.

With unit-variance, independent coordinates the mean update is proportional to
`∑ k, p k * h k`. The noise power of the update is proportional to
`∑ k, h k ^ 2`. The moment computation that turns these into a signal-to-noise
ratio, including the dimension and outcome-noise factor `D`, is a paper and
Monte-Carlo step. This file proves only the optimisation over given moments.

Proved here, for every horizon `K`, every delay profile `p` and every filter `h`:

* `lagrange`, `cauchySchwarz`, `cauchySchwarzEqIff`: the matched-filter bound
  and its equality case. The filter is optimal exactly when it is proportional
  to the delay profile.
* `snrLe`, `snrMatched`: `snr D p h ≤ (∑ p ^ 2) / D`, with equality for `h = p`.
  For an exact delay `τ` an exact `τ`-step buffer attains the bound.
* `stateBound`, `bessel`: a filter confined to the span of `k` orthonormal
  profiles is limited by the energy of `p` in that span. It never beats a full
  buffer.
* `decayingTraceBound`: any filter whose magnitude does not increase with lag
  (a leaky integrator, or any passive decaying memory) recovers at most
  `1 / (τ + 1)` of the attainable signal for an exact delay `τ`.
* `geometricTraceOptimum`, `geometricTraceAttained`: for `x` in `[0, 1]`, `x ^ τ * (1 - x)` is at
  most `τ ^ τ / (τ + 1) ^ (τ + 1)`, attained at `x = τ / (τ + 1)`. That this expression, with
  `x = γ ^ 2`, is the efficiency of the stationary trace `h k = γ ^ k` is not proved here.
* `forgettingCurvature`: at a minimum of task A with Hessian `Sᵀ S`, any
  velocity `v` that lowers task B's loss at rate `⟪g, v⟫` raises A's loss with
  curvature at least `⟪g, v⟫ ^ 2 / ‖S u‖ ^ 2` when `g = Sᵀ S u`.

Known results, cited rather than claimed: Cauchy–Schwarz and the matched filter
(North 1943), node-perturbation and three-factor rules as unbiased gradient
estimators with variance growing with dimension (Werfel, Xie and Seung 2005),
and the quadratic stability–plasticity trade-off behind orthogonal gradient
descent and elastic consolidation (Anderson and Duffin 1969; Kirkpatrick et al.
2017; Farajtabar et al. 2020). The contribution is the translation of the
question "how many states per site, and why forget?" into these bounds. The
statement that forgetting is necessary holds only for a one-state decaying
trace. A `k`-state memory pays only the best `k`-dimensional filter.
-/

namespace Dao.Analysis.Dynamics.EligibilitySNR

open scoped BigOperators
open Finset

/-! ## 1. Matched filter -/

section Filter

variable {K : ℕ}

theorem lagrange (p h : Fin K → ℝ) :
    (∑ i, p i ^ 2) * (∑ i, h i ^ 2) - (∑ i, p i * h i) ^ 2 =
      (∑ i, ∑ j, (p i * h j - p j * h i) ^ 2) / 2 := by
  have e1 : ∑ i, ∑ j, (p i * h j - p j * h i) ^ 2 =
      ∑ i, ∑ j, p i ^ 2 * h j ^ 2 + ∑ i, ∑ j, p j ^ 2 * h i ^ 2 -
        2 * ∑ i, ∑ j, (p i * h i) * (p j * h j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have e2 : ∑ i, ∑ j, p i ^ 2 * h j ^ 2 = (∑ i, p i ^ 2) * (∑ i, h i ^ 2) :=
    (Finset.sum_mul_sum _ _ _ _).symm
  have e3 : ∑ i, ∑ j, p j ^ 2 * h i ^ 2 = (∑ i, p i ^ 2) * (∑ i, h i ^ 2) := by
    rw [Finset.sum_comm]; exact e2
  have e4 : ∑ i, ∑ j, (p i * h i) * (p j * h j) = (∑ i, p i * h i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  rw [e1, e2, e3, e4]
  ring

theorem cauchySchwarz (p h : Fin K → ℝ) :
    (∑ i, p i * h i) ^ 2 ≤ (∑ i, p i ^ 2) * (∑ i, h i ^ 2) := by
  have hl := lagrange p h
  have hnn : 0 ≤ ∑ i, ∑ j, (p i * h j - p j * h i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

/-- Equality in the matched-filter bound holds exactly for proportional profiles. -/
theorem cauchySchwarzEqIff (p h : Fin K → ℝ) :
    (∑ i, p i * h i) ^ 2 = (∑ i, p i ^ 2) * (∑ i, h i ^ 2) ↔
      ∀ i j, p i * h j = p j * h i := by
  have hl := lagrange p h
  constructor
  · intro heq i j
    have hz : ∑ i, ∑ j, (p i * h j - p j * h i) ^ 2 = 0 := by linarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg (p i * h j - p j * h i)).mp hz i (mem_univ _)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      sq_nonneg (p i * h j - p j * h i)).mp hi j (mem_univ _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hij
    linarith
  · intro hprop
    have hz : ∑ i, ∑ j, (p i * h j - p j * h i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hprop i j]; ring
    rw [hz] at hl
    linarith

/-- Signal-to-noise ratio of the trace update, given the moment factor `D > 0`
(dimension times one plus the outcome-noise ratio). -/
noncomputable def snr (D : ℝ) (p h : Fin K → ℝ) : ℝ :=
  (∑ i, p i * h i) ^ 2 / (D * ∑ i, h i ^ 2)

theorem snrLe {D : ℝ} (hD : 0 < D) (p h : Fin K → ℝ) :
    snr D p h ≤ (∑ i, p i ^ 2) / D := by
  unfold snr
  have hH : 0 ≤ ∑ i, h i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hP : 0 ≤ ∑ i, p i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hH.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, div_zero]; exact div_nonneg hP hD.le
  · rw [div_le_div_iff₀ (mul_pos hD hpos) hD]
    have := cauchySchwarz p h
    nlinarith

theorem snrMatched {D : ℝ} (hD : 0 < D) (p : Fin K → ℝ) (hp : p ≠ 0) :
    snr D p p = (∑ i, p i ^ 2) / D := by
  unfold snr
  have hpos : 0 < ∑ i, p i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (fun j _ => sq_nonneg (p j)) (mem_univ i))
  have hsq : ∑ i, p i * p i = ∑ i, p i ^ 2 := Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [hsq]
  field_simp

end Filter

/-! ## 2. A local state of dimension `k` -/

section State

variable {K k : ℕ}

/-- `b` lists `k` orthonormal lag profiles. -/
def Orthonormal (b : Fin k → Fin K → ℝ) : Prop :=
  ∀ a c, ∑ i, b a i * b c i = if a = c then 1 else 0

/-- The filter realised by coefficients `c` on the profiles `b`. -/
def combine (b : Fin k → Fin K → ℝ) (c : Fin k → ℝ) : Fin K → ℝ :=
  fun i => ∑ a, c a * b a i

/-- Energy of the delay profile inside the span of `b`. -/
def captured (b : Fin k → Fin K → ℝ) (p : Fin K → ℝ) : ℝ :=
  ∑ a, (∑ i, p i * b a i) ^ 2

theorem dotCombine (b : Fin k → Fin K → ℝ) (c : Fin k → ℝ) (p : Fin K → ℝ) :
    ∑ i, p i * combine b c i = ∑ a, c a * ∑ i, p i * b a i := by
  unfold combine
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

theorem normCombine {b : Fin k → Fin K → ℝ} (hb : Orthonormal b) (c : Fin k → ℝ) :
    ∑ i, combine b c i ^ 2 = ∑ a, c a ^ 2 := by
  have h1 : ∑ i, combine b c i ^ 2 = ∑ a, c a * ∑ i, combine b c i * b a i := by
    have := dotCombine b c (combine b c)
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => sq _
  rw [h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 : ∑ i, combine b c i * b a i = c a := by
    unfold combine
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ a', ∑ i, c a' * b a' i * b a i = c a' * (if a' = a then 1 else 0) := by
      intro a'
      rw [← hb a' a, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [this]
    simp
  rw [h2, sq]

/-- A `k`-state linear trace cannot recover more than the energy of the delay
profile inside its span. -/
theorem stateBound {b : Fin k → Fin K → ℝ} (hb : Orthonormal b) (c : Fin k → ℝ)
    (p : Fin K → ℝ) :
    (∑ i, p i * combine b c i) ^ 2 ≤ captured b p * ∑ i, combine b c i ^ 2 := by
  rw [dotCombine, normCombine hb, captured]
  have := cauchySchwarz c (fun a => ∑ i, p i * b a i)
  linarith [mul_comm (∑ a, c a ^ 2) (∑ a, (∑ i, p i * b a i) ^ 2)]

/-- The bound is attained by projecting the delay profile onto the span. -/
theorem stateBoundAttained {b : Fin k → Fin K → ℝ} (hb : Orthonormal b)
    (p : Fin K → ℝ) :
    let c := fun a => ∑ i, p i * b a i
    (∑ i, p i * combine b c i) ^ 2 = captured b p * ∑ i, combine b c i ^ 2 := by
  intro c
  rw [dotCombine, normCombine hb, captured]
  have : ∑ a, c a * ∑ i, p i * b a i = ∑ a, c a ^ 2 :=
    Finset.sum_congr rfl fun a _ => (sq _).symm
  rw [this, sq]

/-- Bessel: a `k`-state memory never beats a full buffer. -/
theorem bessel {b : Fin k → Fin K → ℝ} (hb : Orthonormal b) (p : Fin K → ℝ) :
    captured b p ≤ ∑ i, p i ^ 2 := by
  have hA := stateBoundAttained hb p
  set c := fun a => ∑ i, p i * b a i with hc
  have hdot : ∑ i, p i * combine b c i = captured b p := by
    rw [dotCombine, captured]
    exact Finset.sum_congr rfl fun a _ => (sq _).symm
  have hn : ∑ i, combine b c i ^ 2 = captured b p := by
    rw [normCombine hb, captured]
  have hcs := cauchySchwarz p (combine b c)
  rw [hdot, hn] at hcs
  have hnn : 0 ≤ captured b p := Finset.sum_nonneg fun a _ => sq_nonneg _
  rcases hnn.eq_or_lt with h0 | hpos
  · rw [← h0]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · nlinarith

end State

/-! ## 3. One decaying state -/

/-- Exact delay `τ`: a filter whose magnitude does not grow with lag collects at
most `1 / (τ + 1)` of its energy at lag `τ`. -/
theorem decayingTraceBound {K : ℕ} (h : Fin K → ℝ) (τ : Fin K)
    (hmono : ∀ i : Fin K, i ≤ τ → h τ ^ 2 ≤ h i ^ 2) :
    ((τ : ℕ) + 1 : ℝ) * h τ ^ 2 ≤ ∑ i, h i ^ 2 := by
  have hsub : (Finset.univ.filter fun i : Fin K => i ≤ τ) ⊆ Finset.univ :=
    Finset.filter_subset _ _
  have hcard : (Finset.univ.filter fun i : Fin K => i ≤ τ).card = (τ : ℕ) + 1 := by
    have : (Finset.univ.filter fun i : Fin K => i ≤ τ) = Finset.Iic τ := by
      ext i; simp
    rw [this, Fin.card_Iic]
  calc ((τ : ℕ) + 1 : ℝ) * h τ ^ 2
      = ∑ _i ∈ Finset.univ.filter (fun i : Fin K => i ≤ τ), h τ ^ 2 := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin K => i ≤ τ), h i ^ 2 :=
        Finset.sum_le_sum fun i hi => hmono i (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i, h i ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => sq_nonneg _

/-- Weighted AM–GM for one expression in `x`; no trace appears in the statement:
`x ^ τ * (1 - x) ≤ τ ^ τ / (τ + 1) ^ (τ + 1)` on `[0, 1]`. -/
theorem geometricTraceOptimum (τ : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ((τ : ℝ) + 1) ^ (τ + 1) * (x ^ τ * (1 - x)) ≤ (τ : ℝ) ^ τ := by
  rcases Nat.eq_zero_or_pos τ with rfl | hτ
  · simp; linarith
  rcases h0.eq_or_lt with rfl | hx
  · rw [zero_pow hτ.ne']; simp
  -- Bernoulli with `u = (τ + 1) x / τ`: `u ^ τ * (τ + 1 - τ u) ≤ 1`.
  have hτr : (0 : ℝ) < τ := by exact_mod_cast hτ
  set u : ℝ := ((τ : ℝ) + 1) * x / τ with hu
  have hupos : 0 < u := by positivity
  have hbern : 1 + (τ : ℝ) * ((1 - u) / u) ≤ (1 + (1 - u) / u) ^ τ := by
    apply one_add_mul_le_pow
    have : (1 - u) / u = 1 / u - 1 := by field_simp
    rw [this]
    have : 0 < 1 / u := by positivity
    linarith
  have hone : 1 + (1 - u) / u = 1 / u := by field_simp; ring
  rw [hone, one_div_pow] at hbern
  have hupow : 0 < u ^ τ := pow_pos hupos τ
  have hkey : u ^ τ * ((τ : ℝ) + 1 - τ * u) ≤ 1 := by
    have h2 : u ^ τ * (1 + (τ : ℝ) * ((1 - u) / u)) ≤ 1 := by
      calc u ^ τ * (1 + (τ : ℝ) * ((1 - u) / u)) ≤ u ^ τ * (1 / u ^ τ) :=
            mul_le_mul_of_nonneg_left hbern hupow.le
        _ = 1 := by field_simp
    have h3 : (τ : ℝ) + 1 - τ * u ≤ 1 + (τ : ℝ) * ((1 - u) / u) := by
      have : 1 + (τ : ℝ) * ((1 - u) / u) - ((τ : ℝ) + 1 - τ * u) = τ * (u - 1) ^ 2 / u := by
        field_simp; ring
      have : 0 ≤ τ * (u - 1) ^ 2 / u := by positivity
      linarith
    calc u ^ τ * ((τ : ℝ) + 1 - τ * u) ≤ u ^ τ * (1 + (τ : ℝ) * ((1 - u) / u)) :=
          mul_le_mul_of_nonneg_left h3 hupow.le
      _ ≤ 1 := h2
  -- Translate back to `x`.
  have hx' : x = (τ : ℝ) * u / ((τ : ℝ) + 1) := by rw [hu]; field_simp
  have hlhs : ((τ : ℝ) + 1) ^ (τ + 1) * (x ^ τ * (1 - x)) =
      (τ : ℝ) ^ τ * (u ^ τ * ((τ : ℝ) + 1 - τ * u)) := by
    rw [hx', div_pow, mul_pow, pow_succ]
    field_simp
  rw [hlhs]
  have hτpow : 0 ≤ (τ : ℝ) ^ τ := by positivity
  calc (τ : ℝ) ^ τ * (u ^ τ * ((τ : ℝ) + 1 - τ * u)) ≤ (τ : ℝ) ^ τ * 1 :=
        mul_le_mul_of_nonneg_left hkey hτpow
    _ = (τ : ℝ) ^ τ := mul_one _

/-- The expression `x ^ τ * (1 - x)` attains the bound of `geometricTraceOptimum` at
`x = τ / (τ + 1)`. That a stationary trace has this value is not stated here. -/
theorem geometricTraceAttained (τ : ℕ) :
    ((τ : ℝ) + 1) ^ (τ + 1) *
      (((τ : ℝ) / (τ + 1)) ^ τ * (1 - (τ : ℝ) / (τ + 1))) = (τ : ℝ) ^ τ := by
  have h : (τ : ℝ) + 1 ≠ 0 := by positivity
  rw [div_pow, pow_succ]
  field_simp
  ring

/-! ## 4. Forgetting curvature at a task-A minimum -/

section Curvature

variable {r d : ℕ}

/-- `S` factors the task-A Hessian as `Sᵀ S`. Every positive semidefinite matrix
admits such a factor. -/
def apply (S : Fin r → Fin d → ℝ) (v : Fin d → ℝ) : Fin r → ℝ :=
  fun a => ∑ i, S a i * v i

/-- `Sᵀ S u`. -/
def gram (S : Fin r → Fin d → ℝ) (u : Fin d → ℝ) : Fin d → ℝ :=
  fun i => ∑ a, S a i * apply S u a

theorem gramDot (S : Fin r → Fin d → ℝ) (u v : Fin d → ℝ) :
    ∑ i, gram S u i * v i = ∑ a, apply S u a * apply S v a := by
  unfold gram
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  change ∑ i, S a i * apply S u a * v i = apply S u a * ∑ i, S a i * v i
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Let task A sit at a minimum with Hessian `Sᵀ S`, and let task B's gradient
there be `g = Sᵀ S u`. Along any velocity `v`, B's loss changes at rate
`⟪g, v⟫` and A's loss has curvature `‖S v‖ ^ 2`. Then
`⟪g, v⟫ ^ 2 ≤ ‖S u‖ ^ 2 * ‖S v‖ ^ 2`, with equality for `v = -u`. Any update
rule pays at least this much forgetting curvature per squared learning rate.
If `g` is not of the form `Sᵀ S u`, a direction in the null space of `S`
learns B with zero curvature in A. That case is not formalised here. -/
theorem forgettingCurvature (S : Fin r → Fin d → ℝ) (u v : Fin d → ℝ) :
    (∑ i, gram S u i * v i) ^ 2 ≤
      (∑ a, apply S u a ^ 2) * (∑ a, apply S v a ^ 2) := by
  rw [gramDot]
  exact cauchySchwarz _ _

theorem forgettingCurvatureAttained (S : Fin r → Fin d → ℝ) (u : Fin d → ℝ) :
    (∑ i, gram S u i * (-u) i) ^ 2 =
      (∑ a, apply S u a ^ 2) * (∑ a, apply S (-u) a ^ 2) := by
  rw [gramDot]
  have : apply S (-u) = -apply S u := by
    funext a; simp [apply, Finset.sum_neg_distrib]
  rw [this]
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_sq]
  rw [← sq]
  have : ∑ a, apply S u a * apply S u a = ∑ a, apply S u a ^ 2 :=
    Finset.sum_congr rfl fun a _ => (sq _).symm
  rw [this, sq]

/-- Quadratic excess loss `(1 / 2) ‖S (θ - θ*)‖²` around minimizer `θ*`. -/
noncomputable def excess (S : Fin r → Fin d → ℝ) (θstar θ : Fin d → ℝ) : ℝ :=
  (∑ a, apply S (fun i => θ i - θstar i) a ^ 2) / 2

theorem excessNonneg (S : Fin r → Fin d → ℝ) (θstar θ : Fin d → ℝ) :
    0 ≤ excess S θstar θ := by
  unfold excess
  exact div_nonneg (Finset.sum_nonneg fun a _ => sq_nonneg _) (by norm_num)

/-- **Overparameterized Nullspace Compromise (`zeroJointExcessIff`, T4.1):**
Two PSD quadratic tasks `H_A = S_Aᵀ S_A`, `H_B = S_Bᵀ S_B` admit a zero-excess compromise
`θ` if and only if the optimum shift `θ_B - θ_A` lies in `ker(S_A) + ker(S_B)`. -/
theorem zeroJointExcessIff {rA rB : ℕ} (SA : Fin rA → Fin d → ℝ) (SB : Fin rB → Fin d → ℝ)
    (θA θB : Fin d → ℝ) :
    (∃ θ : Fin d → ℝ,
      (∀ a, apply SA (fun i => θ i - θA i) a = 0) ∧
      (∀ b, apply SB (fun i => θ i - θB i) b = 0)) ↔
    (∃ u v : Fin d → ℝ,
      (∀ a, apply SA u a = 0) ∧ (∀ b, apply SB v b = 0) ∧
      ∀ i, θB i - θA i = u i + v i) := by
  constructor
  · rintro ⟨θ, hA, hB⟩
    refine ⟨fun i => θ i - θA i, fun i => θB i - θ i, hA, ?_, fun i => by ring⟩
    intro b
    have hNeg : apply SB (fun i => θB i - θ i) b = -apply SB (fun i => θ i - θB i) b := by
      unfold apply
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hNeg, hB b, neg_zero]
  · rintro ⟨u, v, hu, hv, hΔ⟩
    refine ⟨fun i => θA i + u i, ?_, ?_⟩
    · intro a
      have hEq : (fun i => θA i + u i - θA i) = u := funext fun i => by ring
      rw [hEq]; exact hu a
    · intro b
      have hEq : (fun i => θA i + u i - θB i) = fun i => -v i :=
        funext fun i => by linarith [hΔ i]
      rw [hEq]
      have hNeg : apply SB (fun i => -v i) b = -apply SB v b := by
        unfold apply
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hNeg, hv b, neg_zero]

/-- **Anderson–Duffin Parallel-Sum Pareto Lower Bound (`parallelSumPareto`, T4.1):**
If `θstar` satisfies the joint stationarity condition
`H_A (θstar - θA) + lam * H_B (θstar - θB) = 0` for `lam ≥ 0`, then:
1. For every `θ`, `E_A(θ) + lam * E_B(θ) = (E_A(θstar) + lam * E_B(θstar)) + E_A(θ - θstar) + lam * E_B(θ - θstar)`,
   hence `θstar` is a global minimizer.
2. The minimum combined excess equals the parallel-sum pairing
   `(1 / 2) * ⟪H_A (θstar - θA), θB - θA⟫` (Anderson and Duffin 1969). -/
theorem parallelSumPareto {rA rB : ℕ} (SA : Fin rA → Fin d → ℝ) (SB : Fin rB → Fin d → ℝ)
    (θA θB θstar : Fin d → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hstat : ∀ i, gram SA (fun j => θstar j - θA j) i +
      lam * gram SB (fun j => θstar j - θB j) i = 0) :
    (∀ θ : Fin d → ℝ,
      excess SA θA θ + lam * excess SB θB θ =
        (excess SA θA θstar + lam * excess SB θB θstar) +
        excess SA θstar θ + lam * excess SB θstar θ) ∧
    (∀ θ : Fin d → ℝ,
      excess SA θA θstar + lam * excess SB θB θstar ≤
        excess SA θA θ + lam * excess SB θB θ) ∧
    excess SA θA θstar + lam * excess SB θB θstar =
      (∑ i, gram SA (fun j => θstar j - θA j) i * (θB i - θA i)) / 2 := by
  have hApplyAdd : ∀ {r' : ℕ} (S : Fin r' → Fin d → ℝ) (x y : Fin d → ℝ) (a : Fin r'),
      apply S (fun i => x i + y i) a = apply S x a + apply S y a := by
    intro r' S x y a
    unfold apply
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hExcessExpand : ∀ {r' : ℕ} (S : Fin r' → Fin d → ℝ) (p q θ : Fin d → ℝ),
      excess S p θ = excess S p q + excess S q θ +
        ∑ i, gram S (fun j => q j - p j) i * (θ i - q i) := by
    intro r' S p q θ
    rw [gramDot]
    unfold excess
    have hSplit : ∀ a, apply S (fun i => θ i - p i) a =
        apply S (fun i => q i - p i) a + apply S (fun i => θ i - q i) a := by
      intro a
      have : (fun i => θ i - p i) = fun i => (q i - p i) + (θ i - q i) :=
        funext fun i => by ring
      rw [this, hApplyAdd]
    simp_rw [hSplit]
    have hSq : ∑ a, (apply S (fun i => q i - p i) a + apply S (fun i => θ i - q i) a) ^ 2 =
        ∑ a, apply S (fun i => q i - p i) a ^ 2 +
        ∑ a, apply S (fun i => θ i - q i) a ^ 2 +
        2 * ∑ a, apply S (fun i => q i - p i) a * apply S (fun i => θ i - q i) a := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hSq]; ring
  have hExact : ∀ θ : Fin d → ℝ,
      excess SA θA θ + lam * excess SB θB θ =
        (excess SA θA θstar + lam * excess SB θB θstar) +
        excess SA θstar θ + lam * excess SB θstar θ := by
    intro θ
    rw [hExcessExpand SA θA θstar θ, hExcessExpand SB θB θstar θ]
    have hCross : ∑ i, gram SA (fun j => θstar j - θA j) i * (θ i - θstar i) +
        lam * ∑ i, gram SB (fun j => θstar j - θB j) i * (θ i - θstar i) = 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi := hstat i
      calc gram SA (fun j => θstar j - θA j) i * (θ i - θstar i) +
            lam * (gram SB (fun j => θstar j - θB j) i * (θ i - θstar i))
          = (gram SA (fun j => θstar j - θA j) i +
              lam * gram SB (fun j => θstar j - θB j) i) * (θ i - θstar i) := by ring
        _ = 0 := by rw [hi, zero_mul]
    linarith
  have hMin : ∀ θ : Fin d → ℝ,
      excess SA θA θstar + lam * excess SB θB θstar ≤
        excess SA θA θ + lam * excess SB θB θ := by
    intro θ
    rw [hExact θ]
    have h1 := excessNonneg SA θstar θ
    have h2 := mul_nonneg hlam (excessNonneg SB θstar θ)
    linarith
  have hVal : excess SA θA θstar + lam * excess SB θB θstar =
      (∑ i, gram SA (fun j => θstar j - θA j) i * (θB i - θA i)) / 2 := by
    have hA : excess SA θA θstar =
        (∑ i, gram SA (fun j => θstar j - θA j) i * (θstar i - θA i)) / 2 := by
      rw [gramDot]; unfold excess
      congr 1; exact Finset.sum_congr rfl fun a _ => sq _
    have hB : excess SB θB θstar =
        (∑ i, gram SB (fun j => θstar j - θB j) i * (θstar i - θB i)) / 2 := by
      rw [gramDot]; unfold excess
      congr 1; exact Finset.sum_congr rfl fun a _ => sq _
    rw [hA, hB]
    have hSum : ∑ i, gram SA (fun j => θstar j - θA j) i * (θstar i - θA i) +
        lam * ∑ i, gram SB (fun j => θstar j - θB j) i * (θstar i - θB i) =
        ∑ i, gram SA (fun j => θstar j - θA j) i * (θB i - θA i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : lam * gram SB (fun j => θstar j - θB j) i =
          -gram SA (fun j => θstar j - θA j) i := by linarith [hstat i]
      calc gram SA (fun j => θstar j - θA j) i * (θstar i - θA i) +
            lam * (gram SB (fun j => θstar j - θB j) i * (θstar i - θB i))
          = gram SA (fun j => θstar j - θA j) i * (θstar i - θA i) +
            (lam * gram SB (fun j => θstar j - θB j) i) * (θstar i - θB i) := by ring
        _ = gram SA (fun j => θstar j - θA j) i * (θstar i - θA i) +
            (-gram SA (fun j => θstar j - θA j) i) * (θstar i - θB i) := by rw [h1]
        _ = gram SA (fun j => θstar j - θA j) i * (θB i - θA i) := by ring
    linarith
  exact ⟨hExact, hMin, hVal⟩

end Curvature

end Dao.Analysis.Dynamics.EligibilitySNR
