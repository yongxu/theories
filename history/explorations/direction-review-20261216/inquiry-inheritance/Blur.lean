import OneMode

/-!
# Sensor noise and the population limit of bilinear prediction

Each side has a finite joint law of clean and noisy features. Only the
two sides are required to be independent. Coefficients on the product
index I × J are arbitrary complex matrices, without a rank constraint.
The calculation uses exact second moments. It gives no guarantee for
nonlinear prediction, finite samples or floating-point implementations.
-/
namespace Blur
open OneMode Dao.Analysis.Probability
open scoped ComplexConjugate
noncomputable section

variable {L R I J : Type} [Fintype L] [Fintype R]
  {μ : FinDist L} {ν : FinDist R} {X U : I → L → ℂ} {Y V : J → R → ℂ}

structure Diagonal (μ : FinDist L) (X U : I → L → ℂ) (d : ℝ) : Prop where
  same : ∀ i, corr μ (X i) (U i) = (d : ℂ)
  other : ∀ i j, i ≠ j → corr μ (X i) (U j) = 0

def cells (X : I → L → ℂ) (Y : J → R → ℂ) (ij : I × J) := product (X ij.1) (Y ij.2)

/-- Products of independent features multiply the two moment scales. -/
theorem tensor {d e : ℝ} (hx : Diagonal μ X U d) (hy : Diagonal ν Y V e) :
    Diagonal (prodDist μ ν) (cells X Y) (cells U V) (d*e) := by
  constructor
  · intro i
    rw [cells, cells, factor, hx.same, hy.same, Complex.ofReal_mul]
  · intro i j h
    rw [cells, cells, factor]
    by_cases a : i.1 = j.1
    · have b : i.2 ≠ j.2 := fun b => h (Prod.ext a b)
      rw [hy.other _ _ b, mul_zero]
    · rw [hx.other _ _ a, zero_mul]

/-- X is observed, U clean. The prediction identity needs the observed
Gram matrix and its cross moment with the clean features. -/
structure Sensor (μ : FinDist L) (X U : I → L → ℂ) (c : ℝ) : Prop where
  observed : Diagonal μ X X (1/2)
  link : Diagonal μ X U (c/2)

def attenuation (η : ℝ) := 1 / Real.sqrt (1 + η^2)
def noisy (η : ℝ) (U G : I → L → ℂ) (i : I) (l : L) :=
  (attenuation η : ℂ) * (U i l + (η : ℂ) * G i l)

theorem attenuation_sq (η : ℝ) : (attenuation η)^2 = 1/(1 + η^2) := by
  rw [attenuation, div_pow, Real.sq_sqrt (by positivity), one_pow]

private theorem flip (μ : FinDist L) (u v : L → ℂ) :
    corr μ u v = conj (corr μ v u) := by
  simp only [corr, map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (v i)]

private theorem perturb (μ : FinDist L) (U G : I → L → ℂ) (η : ℝ) (i : I) (v : L → ℂ) :
    corr μ (noisy η U G i) v =
      (attenuation η : ℂ) * (corr μ (U i) v + (η : ℂ) * corr μ (G i) v) := by
  unfold corr noisy
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp only [map_add, map_mul, Complex.conj_ofReal]
  ring

/-- No Gaussian assumption is needed in the finite model. The independent
zero-mean noise hypothesis can be weakened to the displayed orthogonality. -/
theorem from_noise {G : I → L → ℂ} (clean : Diagonal μ U U (1/2))
    (noise : Diagonal μ G G (1/2)) (off : ∀ i j, corr μ (G i) (U j) = 0) (η : ℝ) :
    Sensor μ (noisy η U G) U (attenuation η) := by
  have symm (i j : I) : corr μ (U i) (G j) = 0 := by rw [flip, off, map_zero]
  have equal (i j : I) : corr μ (G i) (G j) = corr μ (U i) (U j) := by
    by_cases h : i = j
    · subst j
      rw [noise.same, clean.same]
    · rw [noise.other i j h, clean.other i j h]
  have same (i j : I) :
      corr μ (noisy η U G i) (noisy η U G j) = corr μ (U i) (U j) := by
    rw [perturb, flip μ (U i), flip μ (G i), perturb, perturb, off, symm, equal]
    have norm : (attenuation η)^2 * (1 + η^2) = 1 := by
      rw [attenuation_sq, div_mul_cancel₀ _ (by positivity)]
    calc
      _ = (((attenuation η)^2 * (1 + η^2) : ℝ) : ℂ) * corr μ (U i) (U j) := by
        simp only [map_add, map_mul, Complex.conj_ofReal, map_zero, ← flip μ (U i) (U j)]
        push_cast
        ring
      _ = _ := by rw [norm, Complex.ofReal_one, one_mul]
  constructor
  · exact ⟨fun i => (same i i).trans (clean.same i),
      fun i j h => (same i j).trans (clean.other i j h)⟩
  · constructor
    · intro i
      rw [perturb, clean.same, off]
      push_cast
      ring
    · intro i j h
      rw [perturb, clean.other i j h, off]
      ring

variable [Fintype I] [Fintype J]

def form (X : I → L → ℂ) (B : I → ℂ) (l : L) := ∑ i, B i * X i l
def frobSq (B : I → ℂ) := ∑ i, ‖B i‖^2
def shrink (d : ℝ) (W : I → ℂ) (i : I) := (d : ℂ) * W i

private theorem right (μ : FinDist L) (f : L → ℂ) (U : I → L → ℂ) (W : I → ℂ) :
    corr μ f (form U W) = ∑ j, W j * corr μ f (U j) := by
  simp only [corr, form, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem left (μ : FinDist L) (X : I → L → ℂ) (B : I → ℂ) (f : L → ℂ) :
    corr μ (form X B) f = ∑ i, conj (B i) * corr μ (X i) f := by
  simp only [corr, form, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem contraction {d : ℝ} (h : Diagonal μ X U d) (B W : I → ℂ) :
    corr μ (form X B) (form U W) = (d : ℂ) * ∑ i, conj (B i) * W i := by
  rw [left, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [right, Finset.sum_eq_single i]
  · rw [h.same]
    ring
  · intro j _ ne
    rw [h.other i j ne.symm, mul_zero]
  · simp

theorem cost {d : ℝ} (h : Diagonal μ X X d) (B : I → ℂ) :
    energy μ (form X B) = d * frobSq B := by
  have diag := contraction h B B
  simp only [corr, ← Complex.normSq_eq_conj_mul_self] at diag
  apply Complex.ofReal_injective
  simpa only [energy, frobSq, Complex.ofReal_sum, Complex.ofReal_mul, Complex.sq_norm] using diag

private theorem score_corr (μ : FinDist L) (p z : L → ℂ) :
    gain μ p z = 2 * (corr μ p z).re - energy μ p := by
  simp only [gain, score, corr, energy, Complex.re_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- On the observed features the clean target scores exactly as its
projection. Completing the square uses the earlier population regret. -/
theorem decomposition {d : ℝ} (self : Diagonal μ X X (1/4))
    (cross : Diagonal μ X U (d/4)) (B W : I → ℂ) :
    gain μ (form X B) (form U W) =
      (frobSq (shrink d W) - frobSq (B - shrink d W))/4 := by
  have same : corr μ (form X B) (form U W) = corr μ (form X B) (form X (shrink d W)) := by
    rw [contraction cross, contraction self, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [shrink, Complex.ofReal_div, Complex.ofReal_one]
    push_cast
    ring
  have residual : (fun l => form X (shrink d W) l - form X B l) =
      form X (shrink d W - B) := by
    funext l
    simp only [form, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have rev : frobSq (shrink d W - B) = frobSq (B - shrink d W) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply, norm_sub_rev (shrink d W i)]
  have e := regret μ (form X B) (form X (shrink d W))
  rw [residual, cost self, cost self, rev, score_corr, ← same, ← score_corr] at e
  linarith only [e]

variable {c : ℝ}

/-- In the experiment B and W are complex matrices indexed by the pair
of sensor axes. Each side contributes one attenuation factor. -/
theorem bilinear (hx : Sensor μ X U c) (hy : Sensor ν Y V c) (B W : I × J → ℂ) :
    gain (prodDist μ ν) (form (cells X Y) B) (form (cells U V) W) =
      (frobSq (shrink (c^2) W) - frobSq (B - shrink (c^2) W))/4 := by
  have self := tensor hx.observed hy.observed
  have cross := tensor hx.link hy.link
  rw [show (1/2 : ℝ) * (1/2) = 1/4 by norm_num] at self
  rw [show c/2 * (c/2) = c^2/4 by ring] at cross
  exact decomposition self cross B W

private theorem shrunk (d : ℝ) (W : I → ℂ) :
    frobSq (shrink d W) = d^2 * frobSq W := by
  simp only [frobSq, shrink, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, Finset.mul_sum]

private theorem zero_iff (B W : I → ℂ) : frobSq (B - W) = 0 ↔ B = W := by
  rw [frobSq, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  simp [funext_iff, sub_eq_zero]

/-- The population optimum is attained uniquely by shrinking the true
coefficient matrix. This includes the zero matrix. -/
theorem optimum {η : ℝ} (hx : Sensor μ X U (attenuation η))
    (hy : Sensor ν Y V (attenuation η)) (B W : I × J → ℂ) :
    let q := gain (prodDist μ ν) (form (cells X Y) B) (form (cells U V) W)
    let cap := (frobSq W / 4) / (1 + η^2)^2
    q ≤ cap ∧ (q = cap ↔ B = shrink (1 / (1 + η^2)) W) := by
  dsimp only
  rw [bilinear hx hy, attenuation_sq, shrunk]
  have scale : (1 / (1 + η^2))^2 * frobSq W / 4 = (frobSq W / 4) / (1 + η^2)^2 := by
    rw [div_pow, one_pow]
    ring
  rw [sub_div, scale]
  constructor
  · exact sub_le_self _ (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
  · rw [sub_eq_self, div_eq_zero_iff, zero_iff]
    norm_num

/-- At η = 0.65 the best unrestricted bilinear score is about 0.200148
when the clean signal energy is 0.405, strictly below the required 0.2525. -/
theorem strong (hx : Sensor μ X U (attenuation 0.65))
    (hy : Sensor ν Y V (attenuation 0.65)) (B W : I × J → ℂ)
    (mixed : frobSq W / 4 = 0.405) :
    let q := gain (prodDist μ ν) (form (cells X Y) B) (form (cells U V) W)
    q ≤ 64800 / 323761 ∧ q < 0.2525 := by
  have bound := (optimum hx hy B W).1
  rw [mixed, show (0.405 : ℝ) / (1 + 0.65^2)^2 = 64800 / 323761 by norm_num] at bound
  exact ⟨bound, lt_of_le_of_lt bound (by norm_num)⟩

end
#print axioms tensor
#print axioms attenuation_sq
#print axioms from_noise
#print axioms contraction
#print axioms cost
#print axioms decomposition
#print axioms bilinear
#print axioms optimum
#print axioms strong
end Blur
