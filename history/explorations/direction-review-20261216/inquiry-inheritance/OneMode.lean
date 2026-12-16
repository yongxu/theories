import Ternary

/-!
# What one complex product cannot express

The payoff is squared-error improvement over zero. The two inputs follow
an independent product law. Each side supplies two orthonormal signals.
They may be centered, but the bound does not need centering. The two
factors of a forecast may be arbitrary functions of their own inputs.
The result concerns population payoffs for a fixed forecast. It supplies
no finite-test guarantee and assumes no training algorithm.
-/
namespace OneMode
open Dao.Analysis.Probability
open scoped ComplexConjugate
noncomputable section

/-- Four cross moments and the two Bessel inequalities suffice, even
when some energies or coefficients vanish. -/
theorem moment_bound (α β X Y : ℝ) (a b c d : ℂ)
    (hb : 0 ≤ β) (ha : β ≤ α)
    (left : ‖a‖^2 + ‖b‖^2 ≤ X) (right : ‖c‖^2 + ‖d‖^2 ≤ Y) :
    2 * (α * (a*c).re + β * (b*d).re) - X*Y ≤ α^2 := by
  have cross (x y : ℂ) : (x*y).re ≤ ‖x‖ * ‖y‖ := by
    rw [← norm_mul]
    exact Complex.re_le_norm _
  have first := mul_le_mul_of_nonneg_left (cross a c) (hb.trans ha)
  have second := (mul_le_mul_of_nonneg_left (cross b d) hb).trans
    (mul_le_mul_of_nonneg_right ha (by positivity))
  have size := mul_le_mul left right (by positivity) (le_trans (by positivity) left)
  linarith only [first, second, size, sq_nonneg (α - ‖a‖*‖c‖ - ‖b‖*‖d‖),
    sq_nonneg (‖a‖*‖d‖ - ‖b‖*‖c‖)]

variable {I J : Type} [Fintype I] [Fintype J]

def score (p z : ℂ) : ℝ := 2 * (conj p * z).re - ‖p‖^2

/-- When the code is a physical ternary law, the mean of the three
observable scores is exactly the population score at the latent mean. -/
theorem measured (p z : ℂ) :
    Ternary.code z.re z.im 0 * score p ⟨1, 2⟩ +
    Ternary.code z.re z.im 1 * score p ⟨1, -2⟩ +
    Ternary.code z.re z.im 2 * score p ⟨-5/3, 0⟩ = score p z := by
  norm_num [Ternary.code, Matrix.cons_val_two, score, Complex.mul_re]
  ring

def gain (μ : FinDist I) (p z : I → ℂ) : ℝ := ∑ i, μ.w i * score (p i) (z i)
def energy (μ : FinDist I) (p : I → ℂ) : ℝ := ∑ i, μ.w i * ‖p i‖^2
def corr (μ : FinDist I) (p z : I → ℂ) : ℂ := ∑ i, (μ.w i : ℂ) * (conj (p i) * z i)

private theorem expand (μ : FinDist I) (p z : I → ℂ) :
    gain μ p z = 2 * (corr μ p z).re - energy μ p := by
  simp only [gain, score, corr, energy, Complex.re_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem regret (μ : FinDist I) (p z : I → ℂ) :
    energy μ z - gain μ p z = energy μ (fun i => z i - p i) := by
  simp only [energy, gain, score, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub,
      mul_comm (conj (p i))]
  ring

private theorem diag (μ : FinDist I) (p : I → ℂ) :
    corr μ p p = (energy μ p : ℂ) := by
  simp only [energy, corr, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.sq_norm, Complex.normSq_eq_conj_mul_self]

private theorem swap (μ : FinDist I) (p z : I → ℂ) :
    conj (corr μ p z) = corr μ z p := by
  simp only [corr, map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (p i)]

def mix (a b : ℂ) (u v : I → ℂ) (i : I) := a * u i + b * v i

private theorem linear (μ : FinDist I) (p u v : I → ℂ) (a b : ℂ) :
    corr μ p (mix a b u v) = a * corr μ p u + b * corr μ p v := by
  simp only [corr, mix, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem anti (μ : FinDist I) (p u v : I → ℂ) (a b : ℂ) :
    corr μ (mix a b u v) p = conj a * corr μ u p + conj b * corr μ v p := by
  rw [← swap, linear, map_add, map_mul, map_mul, swap, swap]

structure Modes (μ : FinDist I) (u v : I → ℂ) : Prop where
  first : corr μ u u = 1
  second : corr μ v v = 1
  orth : corr μ u v = 0

variable {μ : FinDist I} {ν : FinDist J} {u v : I → ℂ} {s t : J → ℂ}

theorem mixture (h : Modes μ u v) (a b : ℂ) :
    energy μ (mix a b u v) = ‖a‖^2 + ‖b‖^2 := by
  apply Complex.ofReal_injective
  rw [← diag, anti, linear, linear, h.first, h.second, ← swap μ u v, h.orth]
  simp only [Complex.ofReal_add, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, map_zero]
  ring

theorem bessel (h : Modes μ u v) (f : I → ℂ) :
    ‖corr μ f u‖^2 + ‖corr μ f v‖^2 ≤ energy μ f := by
  let a := corr μ u f
  let b := corr μ v f
  have value : gain μ (mix a b u v) f = ‖a‖^2 + ‖b‖^2 := by
    rw [expand, anti, mixture h]
    change 2 * (conj a * a + conj b * b).re - _ = _
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self,
      Complex.add_re, Complex.ofReal_re, Complex.ofReal_re, Complex.sq_norm, Complex.sq_norm]
    ring
  have e := regret μ (mix a b u v) f
  rw [value] at e
  have nn : 0 ≤ energy μ f - (‖a‖^2 + ‖b‖^2) := by
    rw [e]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (μ.nonneg i) (sq_nonneg _)
  rw [← swap μ u f, ← swap μ v f, Complex.norm_conj, Complex.norm_conj]
  exact sub_nonneg.mp nn

def product (f : I → ℂ) (g : J → ℂ) (ij : I × J) := f ij.1 * g ij.2

/-- This factorization is the place where independence is used. -/
theorem factor (μ : FinDist I) (ν : FinDist J) (f u : I → ℂ) (g s : J → ℂ) :
    corr (prodDist μ ν) (product f g) (product u s) = corr μ f u * corr ν g s := by
  unfold corr
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [prodDist, product, Complex.ofReal_mul, map_mul]
  ring

private theorem independent (h : Modes μ u v) (k : Modes ν s t) :
    Modes (prodDist μ ν) (product u s) (product v t) := by
  constructor
  · rw [factor, h.first, k.first, one_mul]
  · rw [factor, h.second, k.second, one_mul]
  · rw [factor, h.orth, zero_mul]

def truth (α β : ℝ) (u v : I → ℂ) (s t : J → ℂ) :=
  mix (α : ℂ) (β : ℂ) (product u s) (product v t)

/-- A constant first argument makes correlation just the mean. -/
def centered (μ : FinDist I) (u v : I → ℂ) :=
  corr μ (fun _ => 1) u = 0 ∧ corr μ (fun _ => 1) v = 0

/-- With both sides centered, even adding two arbitrary local forecasts
cannot improve on zero. Setting either forecast to zero covers one side
acting alone. Orthogonality and unit energy are unnecessary here. -/
theorem additive (h : centered μ u v) (k : centered ν s t) (α β : ℝ)
    (f : I → ℂ) (g : J → ℂ) :
    gain (prodDist μ ν) (fun ij => f ij.1 + g ij.2) (truth α β u v s t) =
      -energy (prodDist μ ν) (fun ij => f ij.1 + g ij.2) := by
  have combine : (fun ij : I × J => f ij.1 + g ij.2) =
      mix 1 1 (product f (fun _ => 1)) (product (fun _ => 1) g) := by
    funext ij
    simp [mix, product]
  rw [combine, expand, anti]
  simp only [truth, linear, factor, h.1, h.2, k.1, k.2, mul_zero, zero_mul, add_zero,
    Complex.zero_re, zero_sub]

/-- Each factor sees its full input. Nonlinear encodings of either side
and arbitrary complex outputs are included. -/
theorem ceiling (h : Modes μ u v) (k : Modes ν s t) (f : I → ℂ) (g : J → ℂ)
    {α β : ℝ} (hb : 0 ≤ β) (ha : β ≤ α) :
    gain (prodDist μ ν) (product f g) (truth α β u v s t) ≤ α^2 := by
  have cost : energy (prodDist μ ν) (product f g) = energy μ f * energy ν g := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, ← diag, ← diag, ← diag, factor]
  rw [expand, cost, truth, linear, factor, factor, Complex.add_re, Complex.mul_re,
    Complex.mul_re (β : ℂ)]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact moment_bound α β _ _ _ _ _ _ hb ha (bessel h f) (bessel k g)

private theorem value (h : Modes μ u v) (k : Modes ν s t) (α β : ℝ) :
    energy (prodDist μ ν) (truth α β u v s t) = α^2 + β^2 := by
  simp only [truth, mixture (independent h k), Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The first product reaches the ceiling, while using both products
recovers the second mode's entire extra value. -/
theorem attained (h : Modes μ u v) (k : Modes ν s t) (α β : ℝ) :
    gain (prodDist μ ν) (product (fun i => (α : ℂ) * u i) s) (truth α β u v s t) = α^2 ∧
    gain (prodDist μ ν) (truth α β u v s t) (truth α β u v s t) = α^2 + β^2 := by
  constructor
  · have residual : (fun ij => truth α β u v s t ij -
        product (fun i => (α : ℂ) * u i) s ij) = truth 0 β u v s t := by
      funext ij
      simp only [truth, mix, product, Complex.ofReal_zero]
      ring
    have e := regret (prodDist μ ν) (product (fun i => (α : ℂ) * u i) s) (truth α β u v s t)
    rw [residual, value h k, value h k] at e
    linarith only [e]
  · rw [expand, diag, value h k, Complex.ofReal_re]
    ring

/-- An unavoidable population squared error, including with perfect
knowledge of the distribution. -/
theorem missing (h : Modes μ u v) (k : Modes ν s t) (f : I → ℂ) (g : J → ℂ)
    {α β : ℝ} (hb : 0 ≤ β) (ha : β ≤ α) :
    β^2 ≤ energy (prodDist μ ν) (fun ij => truth α β u v s t ij - product f g ij) := by
  rw [← regret, value h k]
  linarith only [ceiling h k f g hb ha]

end
#print axioms moment_bound
#print axioms measured
#print axioms regret
#print axioms mixture
#print axioms bessel
#print axioms factor
#print axioms additive
#print axioms ceiling
#print axioms attained
#print axioms missing
end OneMode
