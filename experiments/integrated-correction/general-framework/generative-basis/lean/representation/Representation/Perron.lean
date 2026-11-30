import Representation
import OperationalSpace.WillemsDissipative
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Perron certificates: the rate of a nonnegative web read off a positive profile

`Becoming.Representation.rate` is the least `‖M ^ k‖ ^ (1 / k)` of a step in a normed ring; it
decides vanishing and runaway (`Representation.vanishes_iff`, `Representation.unbounded_of_one_lt`).
Here the step is a real square matrix `M` with nonnegative entries, acting on profiles `ι → ℝ` with
the sup norm (`step M`, a continuous linear map). Its operator norm is the greatest absolute row sum
(`norm_step_le_iff`, for every real square matrix), which is how `Matrix.linfty_opNorm_def` writes
the matrix's `∞`-operator norm.
Mathlib's own `Matrix.linftyOpNormedRing` and `Matrix.IsPrimitive` are not compiled at this pin, so
the step is taken as an operator and primitivity is spelled out as its premise (a positive power with
positive entries).

* **Collatz-Wielandt bounds** (`rate_between`): where a positive profile `v` has
  `lo * v ≤ M v ≤ hi * v` entrywise, the rate lies between `lo` and `hi`. The lower half holds for
  every nonnegative nonzero profile and every `lo` (`le_rate_of_profile`), so the eigenvalue of every
  nonnegative nonzero eigenvector is at most the rate (`eigen_le_rate`). With `v` the ones, the
  least and greatest row sums bound the rate (`rate_rowsum_between`).
* **The rate is the eigenvalue of every positive eigenvector** (`rate_eq_of_eigen`). Read with
  `vanishes_iff` and `unbounded_of_one_lt`: such a web vanishes exactly where that eigenvalue is
  below one (`vanishes_iff_eigen`) and runs away where a nonnegative nonzero profile grows by more
  than one (`runaway_of_profile`); both are corollaries.
* **Decay is certified by a falling profile, exactly** (`rate_lt_one_iff_profile`): the rate is below
  one exactly where some positive profile strictly falls under the step. The profile is constructed
  as the finite sum `∑_{r ≤ k} M ^ r 1` where `‖M ^ (k + 1)‖ < 1`.
* **The same from the left** (`rate_lt_one_iff_left_profile`): exactly where some positive weighting
  `w` has `∑ i, w i * M i j < w j` for every `j`, through `rate_lt_one_iff_transpose` (from which
  `rate_transpose` also follows: the rate of `Mᵀ` is the rate of `M`, for every real square matrix).
  Such a weighting is a storage of the web read as a
  `OperationalSpace.Willems.RelDissipative` component on nonnegative states, with supply zero, so
  every sublevel of the weighted total certifies a viability kernel
  (`storage_of_left_profile`, through `RelDissipative.sublevel_certifies_kernel`;
  `falling_storage_of_rate_lt_one`).

* **The rate bounds every complex eigenvalue** (`eigen_abs_le_rate`, for every real square matrix,
  through `norm_complex_mulVec_le` and `abs_rowsum_le`). So where a nonnegative web has a positive
  eigenvector, its eigenvalue is both the rate and the spectral radius (`rate_is_spectral_radius`);
  with `primitive_rate_is_root` this holds of every primitive web.
* **Monotone in the strengths** (`rate_mono`): entrywise `0 ≤ M ≤ N` gives `rate M ≤ rate N`,
  through `norm_step_eq_ones` (for a nonnegative step the norm is the greatest row sum).
* **Perron's theorem, existence and uniqueness up to scale**: a matrix with positive entries has a
  positive eigenvector at a positive eigenvalue (`exists_pos_eigen_of_pos`, by compactness of the
  simplex), and every nonnegative nonzero eigenvector has that eigenvalue and is a positive multiple
  of it (`pos_eigen_unique`, through `rate_eq_of_eigen`). A nonnegative matrix some positive power of
  which has positive entries has a positive eigenvector at a positive eigenvalue
  (`exists_pos_eigen_of_primitive`), unique up to scale among nonnegative nonzero eigenvectors
  (`pos_eigen_unique_of_primitive`), and its rate is that Perron root (`primitive_rate_is_root`). So
  a primitive web vanishes exactly where its Perron root is below one (`vanishes_iff_eigen` at the
  eigenvector `primitive_rate_is_root` gives) and runs away where it is above one
  (`runaway_of_profile` at the same eigenvector); both are corollaries. Both premises do
  work: the `1 × 1` zero matrix at power `0` (`primitive_needs_positive_power`) and the `1 × 1`
  matrix `-1` at power `2` (`primitive_needs_nonneg`) have positive powers and no positive
  eigenvector at a positive eigenvalue.
* **Checks**: the juvenile-adult step `!![0, 2; 1, 1]` has rate `2` (`leslie_rate`), the step
  `!![1/2, 1/4; 1/4, 1/2]` rate `3 / 4` (`neumann_rate`), the golden step `!![2, 1; 1, 1]` rate
  `(3 + √5) / 2` (`golden_rate`).

What is not proved: that every nonnegative matrix has a nonnegative eigenvector at its rate (the
reducible case; its half `eigen_le_rate` is proved); that the rate is the largest eigenvalue modulus
of a matrix without a positive eigenvector (Gelfand's formula; its half `eigen_abs_le_rate` is
proved); the simplicity of the Perron root and its strict dominance over the other eigenvalues of a
primitive web (only `‖μ‖ ≤ ρ` is proved, not `‖μ‖ < ρ` for `μ ≠ ρ`); the settling of `n`-kind
proportions (its two-kind constructive case is `Becoming.ShareMixing.uniform_forgetting` and
`bracketed`). `Representation.PerronGap`, which imports this module, proves the dominance, the
simplicity and the settling in these forms. For a matrix with positive entries, with `v` its
positive eigenvector at `ρ` and `n` the number of kinds: the ratios `(M ^ t x) i / (ρ ^ t * v i)`
settle to one common value at a geometric rate (`positive_settles`); every complex eigenvalue
other than `ρ` has modulus at most `(1 - n δ) ρ`, for a `δ > 0` read off the entries
(`positive_gap`); and the generalized eigenspace at `ρ` is the line through `v`
(`positive_simple`). For a nonnegative matrix with a positive power, every complex eigenvalue
other than the rate is strictly smaller in modulus (`primitive_dominance`).
Simplicity as a root of the characteristic polynomial, and the irreducible but imprimitive case,
are not proved there either. The existence proof is classical
(compactness, choice). At landing, once Mathlib's `Analysis.Matrix.Normed` and
`LinearAlgebra.Matrix.Irreducible.Defs` are compiled at the pin, two bridges are owed:
`rate (step M)` equals `rate M` in `Matrix.linftyOpNormedRing` (`Matrix.linfty_opNorm_eq_opNorm`),
and `Matrix.IsPrimitive M` is the premise spelled out here (nonnegative, with a positive power).
-/

open Matrix Filter Topology

namespace Becoming.Representation.Perron

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The step a matrix acts as on profiles `ι → ℝ` with the sup norm. -/
noncomputable def step (M : Matrix ι ι ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)

omit [DecidableEq ι] in
theorem step_apply (M : Matrix ι ι ℝ) (x : ι → ℝ) : step M x = M *ᵥ x := rfl

omit [DecidableEq ι] in
theorem step_mul (M N : Matrix ι ι ℝ) : step (M * N) = step M * step N :=
  ContinuousLinearMap.ext fun x => by
    rw [ContinuousLinearMap.mul_apply, step_apply, step_apply, step_apply, Matrix.mulVec_mulVec]

theorem step_one : step (1 : Matrix ι ι ℝ) = 1 :=
  ContinuousLinearMap.ext fun x => by rw [step_apply, Matrix.one_mulVec, ContinuousLinearMap.one_apply]

theorem step_pow (M : Matrix ι ι ℝ) (n : ℕ) : step (M ^ n) = step M ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, step_one]
  | succ n ih => rw [pow_succ, pow_succ, step_mul, ih]

omit [DecidableEq ι] in
theorem step_smul (c : ℝ) (M : Matrix ι ι ℝ) : step (c • M) = c • step M :=
  ContinuousLinearMap.ext fun x => by
    rw [ContinuousLinearMap.smul_apply, step_apply, step_apply, Matrix.smul_mulVec]

/-! ## Nonnegative steps -/

section Nonneg

variable {M : Matrix ι ι ℝ}

omit [DecidableEq ι] in
theorem mulVec_nonneg' (hM : ∀ i j, 0 ≤ M i j) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (i : ι) :
    0 ≤ (M *ᵥ x) i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hM i j) (hx j)

omit [DecidableEq ι] in
theorem mulVec_mono' (hM : ∀ i j, 0 ≤ M i j) {x y : ι → ℝ} (h : ∀ i, x i ≤ y i) (i : ι) :
    (M *ᵥ x) i ≤ (M *ᵥ y) i :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hM i j)

theorem pow_entry_nonneg (hM : ∀ i j, 0 ≤ M i j) : ∀ n i j, 0 ≤ (M ^ n) i j := by
  intro n
  induction n with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hM k j)

theorem pow_mulVec_le (hM : ∀ i j, 0 ≤ M i j) {v : ι → ℝ} {hi : ℝ} (hhi0 : 0 ≤ hi)
    (hhi : ∀ i, (M *ᵥ v) i ≤ hi * v i) : ∀ n i, (M ^ n *ᵥ v) i ≤ hi ^ n * v i := by
  intro n
  induction n with
  | zero => intro i; simp
  | succ n ih =>
    intro i
    have e : M ^ (n + 1) *ᵥ v = M ^ n *ᵥ (M *ᵥ v) := by rw [pow_succ, Matrix.mulVec_mulVec]
    have h' : ∀ j, (M *ᵥ v) j ≤ (hi • v) j := fun j => by
      rw [Pi.smul_apply, smul_eq_mul]; exact hhi j
    calc (M ^ (n + 1) *ᵥ v) i = (M ^ n *ᵥ (M *ᵥ v)) i := by rw [e]
      _ ≤ (M ^ n *ᵥ (hi • v)) i := mulVec_mono' (pow_entry_nonneg hM n) h' i
      _ = hi * (M ^ n *ᵥ v) i := by rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      _ ≤ hi * (hi ^ n * v i) := mul_le_mul_of_nonneg_left (ih i) hhi0
      _ = hi ^ (n + 1) * v i := by ring

theorem pow_mulVec_ge (hM : ∀ i j, 0 ≤ M i j) {v : ι → ℝ} {lo : ℝ} (hlo0 : 0 ≤ lo)
    (hlo : ∀ i, lo * v i ≤ (M *ᵥ v) i) : ∀ n i, lo ^ n * v i ≤ (M ^ n *ᵥ v) i := by
  intro n
  induction n with
  | zero => intro i; simp
  | succ n ih =>
    intro i
    have e : M ^ (n + 1) *ᵥ v = M ^ n *ᵥ (M *ᵥ v) := by rw [pow_succ, Matrix.mulVec_mulVec]
    have h' : ∀ j, (lo • v) j ≤ (M *ᵥ v) j := fun j => by
      rw [Pi.smul_apply, smul_eq_mul]; exact hlo j
    calc lo ^ (n + 1) * v i = lo * (lo ^ n * v i) := by ring
      _ ≤ lo * (M ^ n *ᵥ v) i := mul_le_mul_of_nonneg_left (ih i) hlo0
      _ = (M ^ n *ᵥ (lo • v)) i := by rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      _ ≤ (M ^ n *ᵥ (M *ᵥ v)) i := mulVec_mono' (pow_entry_nonneg hM n) h' i
      _ = (M ^ (n + 1) *ᵥ v) i := by rw [e]

/-- An eigenvector of `M` at `ρ` is an eigenvector of `M ^ n` at `ρ ^ n`. -/
theorem pow_mulVec_eigen {v : ι → ℝ} {ρ : ℝ} (hρ : M *ᵥ v = ρ • v) :
    ∀ n : ℕ, M ^ n *ᵥ v = ρ ^ n • v
  | 0 => by rw [pow_zero, pow_zero, Matrix.one_mulVec, one_smul]
  | n + 1 => by
    rw [pow_succ, ← Matrix.mulVec_mulVec, hρ, Matrix.mulVec_smul, pow_mulVec_eigen hρ n, smul_smul,
      pow_succ, mul_comm ρ]

omit [DecidableEq ι] in
/-- A nonnegative step that a positive profile `v` carries below `b * v` has operator norm at most
`b` times the profile's spread `K / m`. -/
theorem norm_step_le {P : Matrix ι ι ℝ} (hP : ∀ i j, 0 ≤ P i j) {v : ι → ℝ} {b m K : ℝ} (hb : 0 ≤ b)
    (hm : 0 < m) (hmv : ∀ i, m ≤ v i) (hvK : ∀ i, v i ≤ K) (hK : 0 ≤ K)
    (hPv : ∀ i, (P *ᵥ v) i ≤ b * v i) : ‖step P‖ ≤ b * K / m := by
  have hm' : m ≠ 0 := hm.ne'
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (mul_nonneg hb hK) hm.le) fun x => ?_
  have hxm : 0 ≤ ‖x‖ / m := div_nonneg (norm_nonneg x) hm.le
  rw [step_apply]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (div_nonneg (mul_nonneg hb hK) hm.le) (norm_nonneg x))).2
    fun i => ?_
  have bound : ∀ j, |x j| ≤ ‖x‖ / m * v j := fun j =>
    calc |x j| = ‖x j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x‖ := norm_le_pi_norm x j
      _ = ‖x‖ / m * m := by field_simp
      _ ≤ ‖x‖ / m * v j := mul_le_mul_of_nonneg_left (hmv j) hxm
  calc ‖(P *ᵥ x) i‖ = |∑ j, P i j * x j| := Real.norm_eq_abs _
    _ ≤ ∑ j, |P i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, P i j * (‖x‖ / m * v j) := Finset.sum_le_sum fun j _ => by
        rw [abs_mul, abs_of_nonneg (hP i j)]
        exact mul_le_mul_of_nonneg_left (bound j) (hP i j)
    _ = ‖x‖ / m * (P *ᵥ v) i := by
        rw [show (P *ᵥ v) i = ∑ j, P i j * v j from rfl, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ‖x‖ / m * (b * v i) := mul_le_mul_of_nonneg_left (hPv i) hxm
    _ ≤ ‖x‖ / m * (b * K) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hvK i) hb) hxm
    _ = b * K / m * ‖x‖ := by ring

variable [Nonempty ι]

theorem one_div_succ (k : ℕ) : (1 : ℝ) / (k + 1) = ((k + 1 : ℕ) : ℝ)⁻¹ := by
  push_cast; ring

/-- **The rate is at most `hi`** where a positive profile `v` has `M v ≤ hi * v`. -/
theorem rate_le_of_profile (hM : ∀ i j, 0 ≤ M i j) {v : ι → ℝ} (hv : ∀ i, 0 < v i) {hi : ℝ}
    (hhi : ∀ i, (M *ᵥ v) i ≤ hi * v i) : rate (step M) ≤ hi := by
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min v
  obtain ⟨i₁, hi₁⟩ := Finite.exists_max v
  have hhi0 : 0 ≤ hi := by
    have h2 : 0 ≤ (M *ᵥ v) i₀ := mulVec_nonneg' hM (fun j => (hv j).le) i₀
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.1 hneg) (hv i₀)
    linarith [hhi i₀]
  have hm : 0 < v i₀ := hv i₀
  have hK : 0 < v i₁ := hv i₁
  have bound : ∀ n : ℕ, ‖step M ^ n‖ ≤ hi ^ n * (v i₁ / v i₀) := fun n => by
    rw [← step_pow]
    calc ‖step (M ^ n)‖ ≤ hi ^ n * v i₁ / v i₀ :=
          norm_step_le (pow_entry_nonneg hM n) (pow_nonneg hhi0 n) hm hi₀ hi₁ hK.le
            (pow_mulVec_le hM hhi0 hhi n)
      _ = hi ^ n * (v i₁ / v i₀) := by ring
  have each : ∀ k : ℕ, rate (step M) ≤ hi * (v i₁ / v i₀) ^ ((1 : ℝ) / (k + 1)) := fun k => by
    refine (rate_le (step M) k).trans ?_
    calc ‖step M ^ (k + 1)‖ ^ ((1 : ℝ) / (k + 1))
        ≤ (hi ^ (k + 1) * (v i₁ / v i₀)) ^ ((1 : ℝ) / (k + 1)) :=
          Real.rpow_le_rpow (norm_nonneg _) (bound (k + 1)) (by positivity)
      _ = hi * (v i₁ / v i₀) ^ ((1 : ℝ) / (k + 1)) := by
          rw [one_div_succ, Real.mul_rpow (pow_nonneg hhi0 _) (div_nonneg hK.le hm.le),
            Real.pow_rpow_inv_natCast hhi0 (Nat.succ_ne_zero k)]
  have lim : Tendsto (fun k : ℕ => hi * (v i₁ / v i₀) ^ ((1 : ℝ) / ((k : ℝ) + 1))) atTop
      (𝓝 (hi * (v i₁ / v i₀) ^ (0 : ℝ))) :=
    (((Real.continuousAt_const_rpow (div_pos hK hm).ne').tendsto).comp
      tendsto_one_div_add_atTop_nhds_zero_nat).const_mul hi
  rw [Real.rpow_zero, mul_one] at lim
  exact ge_of_tendsto' lim each

/-- **The rate is at least `lo`** where a nonnegative nonzero profile `v` has `lo * v ≤ M v`. No sign
is asked of `lo` (below zero it is below the rate, `rate_nonneg`), and `v` may vanish in places. -/
theorem le_rate_of_profile (hM : ∀ i j, 0 ≤ M i j) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hv0 : v ≠ 0)
    {lo : ℝ} (hlo : ∀ i, lo * v i ≤ (M *ᵥ v) i) : lo ≤ rate (step M) := by
  by_cases hlo0 : 0 ≤ lo
  swap
  · exact (not_le.1 hlo0).le.trans (rate_nonneg _)
  obtain ⟨i₁, hi₁⟩ := Finite.exists_max v
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    exact hv0 (funext fun j => not_not.1 fun hj => h ⟨j, hj⟩)
  have hvi₁ : 0 < v i₁ := (lt_of_le_of_ne (hv j) (Ne.symm hj)).trans_le (hi₁ j)
  have hvnorm : ‖v‖ ≤ v i₁ := (pi_norm_le_iff_of_nonneg hvi₁.le).2 fun i => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hv i)]; exact hi₁ i
  have hvpos : 0 < ‖v‖ :=
    hvi₁.trans_le ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm v i₁)))
  show lo ≤ ⨅ k : ℕ, ‖step M ^ (k + 1)‖ ^ ((1 : ℝ) / (k + 1))
  refine le_ciInf fun k => ?_
  have hn : lo ^ (k + 1) ≤ ‖step M ^ (k + 1)‖ := by
    rw [← step_pow]
    have h1 : lo ^ (k + 1) * ‖v‖ ≤ ‖step (M ^ (k + 1)) v‖ :=
      calc lo ^ (k + 1) * ‖v‖ ≤ lo ^ (k + 1) * v i₁ := mul_le_mul_of_nonneg_left hvnorm (pow_nonneg hlo0 _)
        _ ≤ (M ^ (k + 1) *ᵥ v) i₁ := pow_mulVec_ge hM hlo0 hlo (k + 1) i₁
        _ ≤ ‖(M ^ (k + 1) *ᵥ v) i₁‖ := (le_abs_self _).trans (Real.norm_eq_abs _).symm.le
        _ ≤ ‖M ^ (k + 1) *ᵥ v‖ := norm_le_pi_norm _ i₁
        _ = ‖step (M ^ (k + 1)) v‖ := rfl
    exact le_of_mul_le_mul_right (h1.trans ((step (M ^ (k + 1))).le_opNorm v)) hvpos
  calc lo = (lo ^ (k + 1)) ^ ((1 : ℝ) / (k + 1)) := by
        rw [one_div_succ, Real.pow_rpow_inv_natCast hlo0 (Nat.succ_ne_zero k)]
    _ ≤ ‖step M ^ (k + 1)‖ ^ ((1 : ℝ) / (k + 1)) :=
        Real.rpow_le_rpow (pow_nonneg hlo0 _) hn (by positivity)

/-- **Collatz-Wielandt bounds.** Where a positive profile `v` has `lo * v ≤ M v ≤ hi * v` entrywise,
the rate of the nonnegative step `M` lies between `lo` and `hi`. -/
theorem rate_between (hM : ∀ i j, 0 ≤ M i j) {v : ι → ℝ} (hv : ∀ i, 0 < v i) {lo hi : ℝ}
    (hlo : ∀ i, lo * v i ≤ (M *ᵥ v) i) (hhi : ∀ i, (M *ᵥ v) i ≤ hi * v i) :
    lo ≤ rate (step M) ∧ rate (step M) ≤ hi :=
  ⟨le_rate_of_profile hM (fun i => (hv i).le)
      (fun h => (hv (Classical.arbitrary ι)).ne' (congrFun h _)) hlo,
    rate_le_of_profile hM hv hhi⟩

/-- **Row sums bound the rate**: the case of the ones profile. -/
theorem rate_rowsum_between (hM : ∀ i j, 0 ≤ M i j) {lo hi : ℝ}
    (hlo : ∀ i, lo ≤ ∑ j, M i j) (hhi : ∀ i, ∑ j, M i j ≤ hi) :
    lo ≤ rate (step M) ∧ rate (step M) ≤ hi :=
  rate_between hM (v := fun _ => 1) (fun _ => one_pos)
    (fun i => by
      show lo * 1 ≤ ∑ j, M i j * 1
      simpa using hlo i)
    (fun i => by
      show ∑ j, M i j * 1 ≤ hi * 1
      simpa using hhi i)

/-- **The eigenvalue of every nonnegative nonzero eigenvector is at most the rate** of a nonnegative
step (the lower Collatz-Wielandt half, `le_rate_of_profile`). This is the part of the reducible
case proved here; that some nonnegative eigenvector has the rate as its eigenvalue is not. -/
theorem eigen_le_rate (hM : ∀ i j, 0 ≤ M i j) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hv0 : v ≠ 0)
    {ρ : ℝ} (hρ : M *ᵥ v = ρ • v) : ρ ≤ rate (step M) :=
  le_rate_of_profile hM hv hv0 fun i => le_of_eq (by rw [hρ, Pi.smul_apply, smul_eq_mul])

/-- **The rate is the eigenvalue of every positive eigenvector** of a nonnegative step. -/
theorem rate_eq_of_eigen (hM : ∀ i j, 0 ≤ M i j) {v : ι → ℝ} (hv : ∀ i, 0 < v i) {ρ : ℝ}
    (hρ : M *ᵥ v = ρ • v) : rate (step M) = ρ :=
  le_antisymm
    (rate_le_of_profile hM hv fun i => le_of_eq (by rw [hρ, Pi.smul_apply, smul_eq_mul]))
    (eigen_le_rate hM (fun i => (hv i).le) (fun h => (hv (Classical.arbitrary ι)).ne' (congrFun h _)) hρ)

/-- Corollary of `Representation.vanishes_iff` and `rate_eq_of_eigen`: a nonnegative web with a
positive eigenvector vanishes exactly where its eigenvalue is below one. -/
theorem vanishes_iff_eigen (hM : ∀ i j, 0 ≤ M i j) {v : ι → ℝ} (hv : ∀ i, 0 < v i) {ρ : ℝ}
    (hρ : M *ᵥ v = ρ • v) : Tendsto (fun n => ‖step M ^ n‖) atTop (𝓝 0) ↔ ρ < 1 := by
  rw [vanishes_iff, rate_eq_of_eigen hM hv hρ]

/-- Corollary of `Representation.unbounded_of_one_lt` and `le_rate_of_profile`: where a nonnegative
nonzero profile grows by a factor above one, the web runs away. -/
theorem runaway_of_profile (hM : ∀ i j, 0 ≤ M i j) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hv0 : v ≠ 0)
    {lo : ℝ} (hlo : ∀ i, lo * v i ≤ (M *ᵥ v) i) (one_lt : 1 < lo) (K : ℝ) : ∃ n, K < ‖step M ^ n‖ :=
  unbounded_of_one_lt (one_lt.trans_le (le_rate_of_profile hM hv hv0 hlo)) K

/-- **The rate is below one exactly where some positive profile strictly falls.** -/
theorem rate_lt_one_iff_profile (hM : ∀ i j, 0 ≤ M i j) :
    rate (step M) < 1 ↔ ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ ∀ i, (M *ᵥ v) i < v i := by
  constructor
  · intro below
    have below' : (⨅ k : ℕ, ‖step M ^ (k + 1)‖ ^ ((1 : ℝ) / (k + 1))) < 1 := below
    obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt below'
    have q1 : ‖step M ^ (k + 1)‖ < 1 := by
      by_contra hnot
      exact absurd hk (not_lt.mpr (Real.one_le_rpow (not_lt.mp hnot) (by positivity)))
    set u : ℕ → ι → ℝ := fun r => M ^ r *ᵥ (fun _ => (1 : ℝ)) with hu
    have u_nonneg : ∀ r i, 0 ≤ u r i := fun r i =>
      mulVec_nonneg' (pow_entry_nonneg hM r) (fun _ => zero_le_one) i
    have u_succ : ∀ r, M *ᵥ u r = u (r + 1) := fun r => by
      simp only [hu]
      rw [Matrix.mulVec_mulVec, ← pow_succ']
    have last : ∀ i, u (k + 1) i < 1 := fun i => by
      have hone : ‖(fun _ => (1 : ℝ) : ι → ℝ)‖ ≤ 1 :=
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by rw [norm_one]
      calc u (k + 1) i ≤ ‖u (k + 1) i‖ := (le_abs_self _).trans (Real.norm_eq_abs _).symm.le
        _ ≤ ‖u (k + 1)‖ := norm_le_pi_norm _ i
        _ = ‖step (M ^ (k + 1)) (fun _ => (1 : ℝ))‖ := rfl
        _ ≤ ‖step (M ^ (k + 1))‖ * ‖(fun _ => (1 : ℝ) : ι → ℝ)‖ := (step (M ^ (k + 1))).le_opNorm _
        _ ≤ ‖step (M ^ (k + 1))‖ * 1 := mul_le_mul_of_nonneg_left hone (norm_nonneg _)
        _ < 1 := by rw [mul_one, step_pow]; exact q1
    refine ⟨∑ r ∈ Finset.range (k + 1), u r, fun i => ?_, fun i => ?_⟩
    · rw [Finset.sum_apply]
      calc (0 : ℝ) < 1 := one_pos
        _ = u 0 i := by simp [hu]
        _ ≤ ∑ r ∈ Finset.range (k + 1), u r i :=
          Finset.single_le_sum (f := fun r => u r i) (fun r _ => u_nonneg r i)
            (Finset.mem_range.2 (Nat.succ_pos k))
    · have shift : M *ᵥ ∑ r ∈ Finset.range (k + 1), u r = ∑ r ∈ Finset.range (k + 1), u (r + 1) := by
        rw [Matrix.mulVec_sum]
        exact Finset.sum_congr rfl fun r _ => u_succ r
      have telescope : ∑ r ∈ Finset.range (k + 1), u (r + 1) + u 0 =
          ∑ r ∈ Finset.range (k + 1), u r + u (k + 1) :=
        (Finset.sum_range_succ' u (k + 1)).symm.trans (Finset.sum_range_succ u (k + 1))
      have hu0 : u 0 i = 1 := by simp [hu]
      have comp := congrFun telescope i
      simp only [Pi.add_apply, Finset.sum_apply] at comp
      rw [shift]
      simp only [Finset.sum_apply]
      linarith [last i]
  · rintro ⟨v, hv, hlt⟩
    obtain ⟨i₁, hmax⟩ := Finite.exists_max (fun i => (M *ᵥ v) i / v i)
    have hq : (M *ᵥ v) i₁ / v i₁ < 1 := (div_lt_one (hv i₁)).2 (hlt i₁)
    exact (rate_le_of_profile hM hv fun i => (div_le_iff₀ (hv i)).1 (hmax i)).trans_lt hq

omit [Nonempty ι] in
/-- Entries are bounded by the operator norm. -/
theorem abs_entry_le (P : Matrix ι ι ℝ) (i j : ι) : |P i j| ≤ ‖step P‖ := by
  have h1 : P i j = (P *ᵥ Pi.single j 1) i := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  calc |P i j| = ‖(P *ᵥ Pi.single j 1) i‖ := by rw [h1, Real.norm_eq_abs]
    _ ≤ ‖P *ᵥ Pi.single j 1‖ := norm_le_pi_norm _ i
    _ = ‖step P (Pi.single j 1)‖ := rfl
    _ ≤ ‖step P‖ * ‖(Pi.single j 1 : ι → ℝ)‖ := (step P).le_opNorm _
    _ = ‖step P‖ := by rw [Pi.norm_single, norm_one, mul_one]

omit [DecidableEq ι] [Nonempty ι] in
/-- The operator norm is at most the sum of the entries' absolute values. -/
theorem norm_step_le_sum (P : Matrix ι ι ℝ) : ‖step P‖ ≤ ∑ i, ∑ j, |P i j| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [step_apply]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  calc ‖(P *ᵥ x) i‖ = |∑ j, P i j * x j| := Real.norm_eq_abs _
    _ ≤ ∑ j, |P i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |P i j| * ‖x‖ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((Real.norm_eq_abs (x j)).symm.le.trans (norm_le_pi_norm x j)) (abs_nonneg _)
    _ = (∑ j, |P i j|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i', ∑ j, |P i' j|) * ‖x‖ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i' => ∑ j, |P i' j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)) (norm_nonneg x)

omit [Nonempty ι] in
theorem norm_transpose_le (P : Matrix ι ι ℝ) :
    ‖step Pᵀ‖ ≤ (Fintype.card ι : ℝ) ^ 2 * ‖step P‖ :=
  calc ‖step Pᵀ‖ ≤ ∑ i, ∑ j, |Pᵀ i j| := norm_step_le_sum _
    _ ≤ ∑ _i : ι, ∑ _j : ι, ‖step P‖ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => abs_entry_le P j i
    _ = (Fintype.card ι : ℝ) ^ 2 * ‖step P‖ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

omit [Nonempty ι] in
theorem tendsto_transpose (M : Matrix ι ι ℝ) (h : Tendsto (fun n => ‖step M ^ n‖) atTop (𝓝 0)) :
    Tendsto (fun n => ‖step Mᵀ ^ n‖) atTop (𝓝 0) := by
  have h2 := h.const_mul ((Fintype.card ι : ℝ) ^ 2)
  rw [mul_zero] at h2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h2
  show ‖step Mᵀ ^ n‖ ≤ (Fintype.card ι : ℝ) ^ 2 * ‖step M ^ n‖
  rw [← step_pow, ← step_pow, ← Matrix.transpose_pow]
  exact norm_transpose_le (M ^ n)

theorem rate_lt_one_iff_transpose (M : Matrix ι ι ℝ) :
    rate (step Mᵀ) < 1 ↔ rate (step M) < 1 := by
  rw [← vanishes_iff, ← vanishes_iff]
  exact ⟨fun h => by simpa using tendsto_transpose Mᵀ h, tendsto_transpose M⟩

omit [DecidableEq ι] [Nonempty ι] in
theorem scale_iff (N : Matrix ι ι ℝ) {r : ℝ} (hr : 0 < r) :
    rate (step (r⁻¹ • N)) < 1 ↔ rate (step N) < r := by
  rw [step_smul, rate_smul, abs_of_pos (inv_pos.2 hr)]
  constructor
  · intro h
    have := mul_lt_mul_of_pos_left h hr
    rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, mul_one] at this
  · intro h
    have := mul_lt_mul_of_pos_left h (inv_pos.2 hr)
    rwa [inv_mul_cancel₀ hr.ne'] at this

theorem lt_of_transpose_lt (M : Matrix ι ι ℝ) (r : ℝ) (hr : rate (step M) < r) :
    rate (step Mᵀ) < r := by
  have r0 : 0 < r := (rate_nonneg _).trans_lt hr
  rw [← scale_iff Mᵀ r0, ← Matrix.transpose_smul, rate_lt_one_iff_transpose, scale_iff M r0]
  exact hr

/-- **The rate of the transpose is the rate**, for every real square matrix. -/
theorem rate_transpose (M : Matrix ι ι ℝ) : rate (step Mᵀ) = rate (step M) :=
  le_antisymm (not_lt.1 fun h => lt_irrefl _ (lt_of_transpose_lt M _ h))
    (not_lt.1 fun h => lt_irrefl (rate (step M)) (by simpa using lt_of_transpose_lt Mᵀ _ h))

omit [DecidableEq ι] [Nonempty ι] in
/-- For a nonnegative step the operator norm is the sup norm of the image of the ones profile (the
greatest row sum). -/
theorem norm_step_eq_ones {P : Matrix ι ι ℝ} (hP : ∀ i j, 0 ≤ P i j) :
    ‖step P‖ = ‖P *ᵥ (fun _ => (1 : ℝ))‖ := by
  have hone : ‖(fun _ => (1 : ℝ) : ι → ℝ)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by rw [norm_one]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_) ?_
  · rw [step_apply]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 fun i => ?_
    calc ‖(P *ᵥ x) i‖ = |∑ j, P i j * x j| := Real.norm_eq_abs _
      _ ≤ ∑ j, |P i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, P i j * 1 * ‖x‖ := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_nonneg (hP i j), mul_one]
          exact mul_le_mul_of_nonneg_left
            ((Real.norm_eq_abs (x j)).symm.le.trans (norm_le_pi_norm x j)) (hP i j)
      _ = (P *ᵥ (fun _ => (1 : ℝ))) i * ‖x‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ ‖P *ᵥ (fun _ => (1 : ℝ))‖ * ‖x‖ := mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm _ i))) (norm_nonneg x)
  · calc ‖P *ᵥ (fun _ => (1 : ℝ))‖ = ‖step P (fun _ => (1 : ℝ))‖ := rfl
      _ ≤ ‖step P‖ * ‖(fun _ => (1 : ℝ) : ι → ℝ)‖ := (step P).le_opNorm _
      _ ≤ ‖step P‖ := mul_le_of_le_one_right (norm_nonneg _) hone

omit [Nonempty ι] in
theorem pow_entry_mono (h0 : ∀ i j, 0 ≤ M i j) {N : Matrix ι ι ℝ} (hle : ∀ i j, M i j ≤ N i j) :
    ∀ n i j, (M ^ n) i j ≤ (N ^ n) i j := by
  intro n
  induction n with
  | zero => intro i j; exact le_refl _
  | succ n ih =>
    intro i j
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul (ih i k) (hle k j) (h0 k j) ((pow_entry_nonneg h0 n i k).trans (ih i k))

omit [Nonempty ι] in
/-- **The rate is monotone in the strengths**: entrywise `0 ≤ M ≤ N` gives `rate M ≤ rate N`. -/
theorem rate_mono (h0 : ∀ i j, 0 ≤ M i j) {N : Matrix ι ι ℝ} (hle : ∀ i j, M i j ≤ N i j) :
    rate (step M) ≤ rate (step N) := by
  have hN0 : ∀ i j, 0 ≤ N i j := fun i j => (h0 i j).trans (hle i j)
  have hn : ∀ n, ‖step M ^ n‖ ≤ ‖step N ^ n‖ := fun n => by
    rw [← step_pow, ← step_pow, norm_step_eq_ones (pow_entry_nonneg h0 n),
      norm_step_eq_ones (pow_entry_nonneg hN0 n)]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have a := mulVec_nonneg' (pow_entry_nonneg h0 n) (fun _ => zero_le_one) i
    have b : (M ^ n *ᵥ fun _ => (1 : ℝ)) i ≤ (N ^ n *ᵥ fun _ => (1 : ℝ)) i :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (pow_entry_mono h0 hle n i j) zero_le_one
    rw [Real.norm_eq_abs, abs_of_nonneg a]
    exact b.trans ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm _ i)))
  show (⨅ k : ℕ, ‖step M ^ (k + 1)‖ ^ ((1 : ℝ) / (k + 1))) ≤
    ⨅ k : ℕ, ‖step N ^ (k + 1)‖ ^ ((1 : ℝ) / (k + 1))
  exact le_ciInf fun k => (ciInf_le (rate_bdd (step M)) k).trans
    (Real.rpow_le_rpow (norm_nonneg _) (hn (k + 1)) (by positivity))

/-- **The rate is below one exactly where some positive weighting strictly falls**:
`∑ i, w i * M i j < w j` for every `j`. -/
theorem rate_lt_one_iff_left_profile (hM : ∀ i j, 0 ≤ M i j) :
    rate (step M) < 1 ↔ ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∀ j, ∑ i, w i * M i j < w j := by
  rw [← rate_lt_one_iff_transpose, rate_lt_one_iff_profile (M := Mᵀ) (fun i j => hM j i)]
  constructor
  · rintro ⟨w, hw, hlt⟩
    exact ⟨w, hw, fun j => (Finset.sum_congr rfl fun i _ => mul_comm (w i) (M i j)).trans_lt (hlt j)⟩
  · rintro ⟨w, hw, hlt⟩
    exact ⟨w, hw, fun j => (Finset.sum_congr rfl fun i _ => mul_comm (M i j) (w i)).trans_lt (hlt j)⟩

end Nonneg

/-! ## The weighting as a storage -/

/-- Nonnegative profiles. -/
abbrev Profiles (ι : Type*) := {x : ι → ℝ // ∀ i, 0 ≤ x i}

omit [DecidableEq ι] in
theorem weighted_le {M : Matrix ι ι ℝ} {w : ι → ℝ} (hsub : ∀ j, ∑ i, w i * M i j ≤ w j)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) : ∑ i, w i * (M *ᵥ x) i ≤ ∑ i, w i * x i :=
  calc ∑ i, w i * (M *ᵥ x) i = ∑ j, (∑ i, w i * M i j) * x j := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ j, w j * x j := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hsub j) (hx j)

/-- The nonnegative web as a Willems component on nonnegative profiles: one step is `x ↦ M x`, the
storage is the `w`-weighted total, the supply is zero. -/
noncomputable def linearComponent (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j) (w : ι → ℝ)
    (hsub : ∀ j, ∑ i, w i * M i j ≤ w j) : OperationalSpace.Willems.RelDissipative (Profiles ι) Unit Unit :=
  OperationalSpace.Willems.RelDissipative.ofDet
    (fun x _ => ⟨M *ᵥ x.1, fun i => mulVec_nonneg' hM x.2 i⟩) (fun _ _ => ())
    (fun x => ∑ i, w i * x.1 i) (fun _ _ => 0)
    (fun x _ => sub_nonpos.2 (weighted_le hsub x.2))

omit [DecidableEq ι] in
/-- **A weighting that does not rise under the web is a storage** (near-definitional): every
sublevel of the weighted total is a viability kernel of the web on nonnegative profiles
(`RelDissipative.sublevel_certifies_kernel`). -/
theorem storage_of_left_profile {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) {w : ι → ℝ}
    (hsub : ∀ j, ∑ i, w i * M i j ≤ w j) (R : ℝ) (x : Profiles ι) (hx : ∑ i, w i * x.1 i ≤ R) :
    Becoming.Viability.Kernel ((linearComponent M hM w hsub).toProcess (fun _ _ => True))
      (fun y => ∑ i, w i * y.1 i ≤ R) x :=
  (linearComponent M hM w hsub).sublevel_certifies_kernel R (fun _ _ _ => le_refl 0) (fun _ h => h) hx

/-- **Below rate one the web has a strictly falling positive storage**, whose sublevels certify
viability kernels (`rate_lt_one_iff_left_profile`, `storage_of_left_profile`). -/
theorem falling_storage_of_rate_lt_one [Nonempty ι] {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (below : rate (step M) < 1) :
    ∃ w : ι → ℝ, ∃ hsub : ∀ j, ∑ i, w i * M i j ≤ w j,
      (∀ i, 0 < w i) ∧ (∀ j, ∑ i, w i * M i j < w j) ∧
      ∀ (R : ℝ) (x : Profiles ι), ∑ i, w i * x.1 i ≤ R →
        Becoming.Viability.Kernel ((linearComponent M hM w hsub).toProcess (fun _ _ => True))
          (fun y => ∑ i, w i * y.1 i ≤ R) x := by
  obtain ⟨w, hw, hlt⟩ := (rate_lt_one_iff_left_profile hM).1 below
  exact ⟨w, fun j => (hlt j).le, hw, hlt, fun R x hx => storage_of_left_profile hM _ R x hx⟩

/-! ## Complex eigenvalues -/

section Complex

omit [DecidableEq ι] in
/-- **Every absolute row sum is at most the operator norm**, for every real square matrix: the
profile of the signs of row `i` has norm at most one and is carried to that row's absolute sum. -/
theorem abs_rowsum_le (P : Matrix ι ι ℝ) (i : ι) : ∑ j, |P i j| ≤ ‖step P‖ := by
  have hxn : ‖(fun j => if 0 ≤ P i j then (1 : ℝ) else -1 : ι → ℝ)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
      show ‖(if 0 ≤ P i j then (1 : ℝ) else -1)‖ ≤ 1
      split_ifs <;> simp
  have hrow : (P *ᵥ fun j => if 0 ≤ P i j then (1 : ℝ) else -1) i = ∑ j, |P i j| := by
    show ∑ j, P i j * (if 0 ≤ P i j then (1 : ℝ) else -1) = ∑ j, |P i j|
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [mul_neg_one, abs_of_neg (not_le.1 h)]
  calc ∑ j, |P i j| = (P *ᵥ fun j => if 0 ≤ P i j then (1 : ℝ) else -1) i := hrow.symm
    _ ≤ ‖(P *ᵥ fun j => if 0 ≤ P i j then (1 : ℝ) else -1) i‖ :=
        (le_abs_self _).trans (Real.norm_eq_abs _).symm.le
    _ ≤ ‖P *ᵥ fun j => if 0 ≤ P i j then (1 : ℝ) else -1‖ := norm_le_pi_norm _ i
    _ = ‖step P (fun j => if 0 ≤ P i j then (1 : ℝ) else -1)‖ := rfl
    _ ≤ ‖step P‖ * ‖(fun j => if 0 ≤ P i j then (1 : ℝ) else -1 : ι → ℝ)‖ := (step P).le_opNorm _
    _ ≤ ‖step P‖ := mul_le_of_le_one_right (norm_nonneg _) hxn

omit [DecidableEq ι] in
/-- **The operator norm is the greatest absolute row sum**, for every real square matrix: for
`0 ≤ b`, `‖step P‖ ≤ b` exactly where every row's absolute sum is at most `b`. That is the
matrix's `∞`-operator norm as `Matrix.linfty_opNorm_def` writes it (the bridge is owed at landing). -/
theorem norm_step_le_iff (P : Matrix ι ι ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ‖step P‖ ≤ b ↔ ∀ i, ∑ j, |P i j| ≤ b := by
  refine ⟨fun h i => (abs_rowsum_le P i).trans h, fun h => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hb fun x => ?_
  rw [step_apply]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hb (norm_nonneg x))).2 fun i => ?_
  calc ‖(P *ᵥ x) i‖ = |∑ j, P i j * x j| := Real.norm_eq_abs _
    _ ≤ ∑ j, |P i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |P i j| * ‖x‖ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((Real.norm_eq_abs (x j)).symm.le.trans (norm_le_pi_norm x j)) (abs_nonneg _)
    _ = (∑ j, |P i j|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ b * ‖x‖ := mul_le_mul_of_nonneg_right (h i) (norm_nonneg x)

omit [DecidableEq ι] in
/-- A real matrix read on complex profiles with the sup norm stretches no profile by more than the
operator norm of its real step (through `abs_rowsum_le`). -/
theorem norm_complex_mulVec_le (P : Matrix ι ι ℝ) (z : ι → ℂ) :
    ‖P.map ((↑) : ℝ → ℂ) *ᵥ z‖ ≤ ‖step P‖ * ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg z))).2 fun i => ?_
  calc ‖(P.map ((↑) : ℝ → ℂ) *ᵥ z) i‖ = ‖∑ j, (P i j : ℂ) * z j‖ := rfl
    _ ≤ ∑ j, ‖(P i j : ℂ) * z j‖ := norm_sum_le _ _
    _ ≤ ∑ j, |P i j| * ‖z‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) (abs_nonneg _)
    _ = (∑ j, |P i j|) * ‖z‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ ‖step P‖ * ‖z‖ := mul_le_mul_of_nonneg_right (abs_rowsum_le P i) (norm_nonneg z)

/-- An eigenvector of a complex matrix `A` at `μ` is an eigenvector of `A ^ n` at `μ ^ n`. -/
theorem complex_pow_mulVec_eigen {A : Matrix ι ι ℂ} {z : ι → ℂ} {μ : ℂ} (h : A *ᵥ z = μ • z) :
    ∀ n : ℕ, A ^ n *ᵥ z = μ ^ n • z
  | 0 => by rw [pow_zero, pow_zero, Matrix.one_mulVec, one_smul]
  | n + 1 => by
    rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, complex_pow_mulVec_eigen h n,
      smul_smul, pow_succ, mul_comm μ]

/-- **Every complex eigenvalue has modulus at most the rate**, for every real square matrix `M`:
where `M`, read on complex profiles, carries a nonzero `z` to `μ • z`, `‖μ‖ ≤ rate (step M)`.
Each power gives `‖μ‖ ^ n * ‖z‖ ≤ ‖step (M ^ n)‖ * ‖z‖` (`norm_complex_mulVec_le`, through
`Matrix.map_pow`). -/
theorem eigen_abs_le_rate (M : Matrix ι ι ℝ) {μ : ℂ} {z : ι → ℂ} (hz : z ≠ 0)
    (h : M.map ((↑) : ℝ → ℂ) *ᵥ z = μ • z) : ‖μ‖ ≤ rate (step M) := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  show ‖μ‖ ≤ ⨅ k : ℕ, ‖step M ^ (k + 1)‖ ^ ((1 : ℝ) / (k + 1))
  refine le_ciInf fun k => ?_
  have hn : ‖μ‖ ^ (k + 1) ≤ ‖step M ^ (k + 1)‖ := by
    rw [← step_pow]
    have hpow : (M ^ (k + 1)).map ((↑) : ℝ → ℂ) = M.map ((↑) : ℝ → ℂ) ^ (k + 1) :=
      Matrix.map_pow M Complex.ofRealHom (k + 1)
    have h1 : ‖μ‖ ^ (k + 1) * ‖z‖ ≤ ‖step (M ^ (k + 1))‖ * ‖z‖ :=
      calc ‖μ‖ ^ (k + 1) * ‖z‖ = ‖(M ^ (k + 1)).map ((↑) : ℝ → ℂ) *ᵥ z‖ := by
            rw [hpow, complex_pow_mulVec_eigen h, norm_smul, norm_pow]
        _ ≤ ‖step (M ^ (k + 1))‖ * ‖z‖ := norm_complex_mulVec_le _ z
    exact le_of_mul_le_mul_right h1 hzpos
  calc ‖μ‖ = (‖μ‖ ^ (k + 1)) ^ ((1 : ℝ) / (k + 1)) := by
        rw [one_div_succ, Real.pow_rpow_inv_natCast (norm_nonneg μ) (Nat.succ_ne_zero k)]
    _ ≤ ‖step M ^ (k + 1)‖ ^ ((1 : ℝ) / (k + 1)) :=
        Real.rpow_le_rpow (pow_nonneg (norm_nonneg μ) _) hn (by positivity)

/-- **Where a positive eigenvector exists, its eigenvalue is the rate and bounds every eigenvalue**:
for a nonnegative step with a positive eigenvector at `ρ`, the rate is `ρ` (`rate_eq_of_eigen`) and
every complex eigenvalue has modulus at most `ρ` (`eigen_abs_le_rate`). Read as the spectral radius
it needs two one-line steps not stated here: `ρ` is itself an eigenvalue (at `v`), and it is at
least zero, being the rate (`rate_nonneg`). For a primitive web the positive eigenvector is supplied
by `primitive_rate_is_root`; that composition is not stated as a theorem. -/
theorem rate_is_spectral_radius [Nonempty ι] {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) {ρ : ℝ} (hρ : M *ᵥ v = ρ • v) :
    rate (step M) = ρ ∧
      ∀ (μ : ℂ) (z : ι → ℂ), z ≠ 0 → M.map ((↑) : ℝ → ℂ) *ᵥ z = μ • z → ‖μ‖ ≤ ρ :=
  ⟨rate_eq_of_eigen hM hv hρ, fun _ _ hz h =>
    le_of_le_of_eq (eigen_abs_le_rate M hz h) (rate_eq_of_eigen hM hv hρ)⟩

end Complex

/-! ## Perron's theorem for positive and primitive matrices -/

section Positive

variable [Nonempty ι]

omit [DecidableEq ι] [Nonempty ι] in
theorem mulVec_pos_of_pos {B : Matrix ι ι ℝ} (hB : ∀ i j, 0 < B i j) {z : ι → ℝ}
    (hz : ∀ i, 0 ≤ z i) (hz0 : z ≠ 0) (i : ι) : 0 < (B *ᵥ z) i := by
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra h
    exact hz0 (funext fun j => not_not.1 fun hj => h ⟨j, hj⟩)
  have hjpos : 0 < z j := lt_of_le_of_ne (hz j) (Ne.symm hj)
  show 0 < ∑ k, B i k * z k
  calc (0 : ℝ) < B i j * z j := mul_pos (hB i j) hjpos
    _ ≤ ∑ k, B i k * z k := Finset.single_le_sum (f := fun k => B i k * z k)
        (fun k _ => mul_nonneg (hB i k).le (hz k)) (Finset.mem_univ j)

omit [DecidableEq ι] [Nonempty ι] in
/-- On the simplex, a growth factor `t` with `t * x ≤ B x` is at most the sum of the entries. -/
theorem bound_of_simplex {B : Matrix ι ι ℝ} (hB : ∀ i j, 0 ≤ B i j) {x : ι → ℝ}
    (hx : x ∈ stdSimplex ℝ ι) {t : ℝ} (ht : ∀ i, t * x i ≤ (B *ᵥ x) i) : t ≤ ∑ i, ∑ j, B i j := by
  have hsum : ∑ i, x i = 1 := hx.2
  have hle1 : ∀ j, x j ≤ 1 := fun j =>
    (Finset.single_le_sum (f := x) (fun k _ => hx.1 k) (Finset.mem_univ j)).trans hsum.le
  calc t = ∑ i, t * x i := by rw [← Finset.mul_sum, hsum, mul_one]
    _ ≤ ∑ i, (B *ᵥ x) i := Finset.sum_le_sum fun i _ => ht i
    _ = ∑ i, ∑ j, B i j * x j := rfl
    _ ≤ ∑ i, ∑ j, B i j := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        (mul_le_mul_of_nonneg_left (hle1 j) (hB i j)).trans_eq (mul_one _)

omit [DecidableEq ι] in
/-- **Perron's theorem, existence, for positive matrices**: a matrix with positive entries has a
positive eigenvector at a positive eigenvalue. Proved by maximizing the growth factor `t` over the
compact set of pairs `(x, t)`, `x` on the simplex and `t * x ≤ B x`. -/
theorem exists_pos_eigen_of_pos {B : Matrix ι ι ℝ} (hB : ∀ i j, 0 < B i j) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ B *ᵥ v = ρ • v := by
  have hB0 : ∀ i j, 0 ≤ B i j := fun i j => (hB i j).le
  have hcont : ∀ i, Continuous fun p : (ι → ℝ) × ℝ => (B *ᵥ p.1) i := fun i => by
    show Continuous fun p : (ι → ℝ) × ℝ => ∑ j, B i j * p.1 j
    exact continuous_finsetSum _ fun j _ => continuous_const.mul ((continuous_apply j).comp continuous_fst)
  let K : Set ((ι → ℝ) × ℝ) := (stdSimplex ℝ ι ×ˢ Set.Icc 0 (∑ i, ∑ j, B i j)) ∩
    ⋂ i, {p : (ι → ℝ) × ℝ | p.2 * p.1 i ≤ (B *ᵥ p.1) i}
  have hKc : IsCompact K := ((isCompact_stdSimplex ℝ ι).prod isCompact_Icc).inter_right
    (isClosed_iInter fun i => isClosed_le (continuous_snd.mul ((continuous_apply i).comp continuous_fst))
      (hcont i))
  have mem : ∀ x t, x ∈ stdSimplex ℝ ι → 0 ≤ t → (∀ i, t * x i ≤ (B *ᵥ x) i) → (x, t) ∈ K :=
    fun x t hx ht hxt => ⟨⟨hx, ht, bound_of_simplex hB0 hx hxt⟩, Set.mem_iInter.2 fun i => hxt i⟩
  -- the uniform profile with the least entry as growth factor
  obtain ⟨⟨a, b⟩, hβ⟩ := Finite.exists_min (fun p : ι × ι => B p.1 p.2)
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  let u : ι → ℝ := fun _ => (Fintype.card ι : ℝ)⁻¹
  have hu : u ∈ stdSimplex ℝ ι := ⟨fun _ => (inv_pos.2 hcard).le, by
    simp only [u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard.ne'⟩
  have huβ : ∀ i, B a b * u i ≤ (B *ᵥ u) i := fun i => by
    show B a b * u i ≤ ∑ j, B i j * u j
    calc B a b * u i ≤ B i i * u i := mul_le_mul_of_nonneg_right (hβ (i, i)) (inv_pos.2 hcard).le
      _ ≤ ∑ j, B i j * u j := Finset.single_le_sum (f := fun j => B i j * u j)
          (fun j _ => mul_nonneg (hB0 i j) (inv_pos.2 hcard).le) (Finset.mem_univ i)
  have hne : K.Nonempty := ⟨(u, B a b), mem u (B a b) hu (hB a b).le huβ⟩
  obtain ⟨⟨x, ρ⟩, hmem, hmax⟩ := hKc.exists_isMaxOn hne continuous_snd.continuousOn
  have hmax' : ∀ q ∈ K, q.2 ≤ ρ := fun q hq => isMaxOn_iff.1 hmax q hq
  have hxS : x ∈ stdSimplex ℝ ι := hmem.1.1
  have hxρ : ∀ i, ρ * x i ≤ (B *ᵥ x) i := fun i => Set.mem_iInter.1 hmem.2 i
  have hρpos : 0 < ρ := (hB a b).trans_le (hmax' _ (mem u (B a b) hu (hB a b).le huβ))
  have hx0 : x ≠ 0 := fun h => by
    have := hxS.2
    rw [h] at this
    simp at this
  have hy : ∀ i, 0 < (B *ᵥ x) i := mulVec_pos_of_pos hB hxS.1 hx0
  have eig : B *ᵥ x = ρ • x := by
    by_contra hneq
    have hz : ∀ i, 0 ≤ (B *ᵥ x - ρ • x) i := fun i => by
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith [hxρ i]
    have hz0 : B *ᵥ x - ρ • x ≠ 0 := fun h => hneq (sub_eq_zero.1 h)
    have hBz : ∀ i, ρ * (B *ᵥ x) i < (B *ᵥ (B *ᵥ x)) i := fun i => by
      have h := mulVec_pos_of_pos hB hz hz0 i
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
      linarith
    obtain ⟨ε, hε, hgrow⟩ : ∃ ε > 0, ∀ i, (ρ + ε) * (B *ᵥ x) i ≤ (B *ᵥ (B *ᵥ x)) i := by
      obtain ⟨i₂, hmin⟩ := Finite.exists_min (fun i => ((B *ᵥ (B *ᵥ x)) i - ρ * (B *ᵥ x) i) / (B *ᵥ x) i)
      refine ⟨_, div_pos (sub_pos.2 (hBz i₂)) (hy i₂), fun i => ?_⟩
      have := (le_div_iff₀ (hy i)).1 (hmin i)
      linarith
    obtain ⟨s, hs, hsdef⟩ : ∃ s, 0 < s ∧ s = ∑ i, (B *ᵥ x) i :=
      ⟨_, Finset.sum_pos (fun i _ => hy i) Finset.univ_nonempty, rfl⟩
    have hy' : s⁻¹ • (B *ᵥ x) ∈ stdSimplex ℝ ι := ⟨fun i => by
        rw [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg (inv_pos.2 hs).le (hy i).le, by
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [← Finset.mul_sum, ← hsdef]
        exact inv_mul_cancel₀ hs.ne'⟩
    have hgrow' : ∀ i, (ρ + ε) * (s⁻¹ • (B *ᵥ x)) i ≤ (B *ᵥ (s⁻¹ • (B *ᵥ x))) i := fun i => by
      rw [Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      calc (ρ + ε) * (s⁻¹ * (B *ᵥ x) i) = s⁻¹ * ((ρ + ε) * (B *ᵥ x) i) := by ring
        _ ≤ s⁻¹ * (B *ᵥ (B *ᵥ x)) i := mul_le_mul_of_nonneg_left (hgrow i) (inv_pos.2 hs).le
    have h2 : ρ + ε ≤ ρ := hmax' (s⁻¹ • (B *ᵥ x), ρ + ε) (mem _ _ hy' (by linarith) hgrow')
    linarith
  refine ⟨ρ, hρpos, x, fun i => ?_, eig⟩
  have h := hy i
  rw [eig, Pi.smul_apply, smul_eq_mul] at h
  by_contra hneg
  nlinarith [not_lt.1 hneg]

/-- **Perron's theorem, uniqueness, for positive matrices**: every nonnegative nonzero eigenvector of
a positive matrix has the same eigenvalue as a positive one (through `rate_eq_of_eigen`) and is a
positive multiple of it. -/
theorem pos_eigen_unique {B : Matrix ι ι ℝ} (hB : ∀ i j, 0 < B i j) {v w : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 ≤ w i) (hw0 : w ≠ 0) {ρ σ : ℝ} (hρ : B *ᵥ v = ρ • v)
    (hσ : B *ᵥ w = σ • w) : σ = ρ ∧ ∃ c : ℝ, 0 < c ∧ w = c • v := by
  have hB0 : ∀ i j, 0 ≤ B i j := fun i j => (hB i j).le
  have hBw : ∀ i, 0 < σ * w i := fun i => by
    have := mulVec_pos_of_pos hB hw hw0 i
    rwa [hσ, Pi.smul_apply, smul_eq_mul] at this
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have hσ0 : 0 < σ := by
    have h := hBw i₀
    by_contra hneg
    nlinarith [hw i₀, not_lt.1 hneg]
  have hwpos : ∀ i, 0 < w i := fun i => by
    have h := hBw i
    by_contra hneg
    nlinarith [not_lt.1 hneg]
  have eq : σ = ρ := (rate_eq_of_eigen hB0 hwpos hσ).symm.trans (rate_eq_of_eigen hB0 hv hρ)
  refine ⟨eq, ?_⟩
  have hρ' : B *ᵥ v = σ • v := by rw [eq]; exact hρ
  obtain ⟨i₁, hmin⟩ := Finite.exists_min (fun i => w i / v i)
  have hcpos : 0 < w i₁ / v i₁ := div_pos (hwpos i₁) (hv i₁)
  refine ⟨w i₁ / v i₁, hcpos, ?_⟩
  by_contra hne
  have hz : ∀ i, 0 ≤ (w - (w i₁ / v i₁) • v) i := fun i => by
    have := (le_div_iff₀ (hv i)).1 (hmin i)
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hz0 : w - (w i₁ / v i₁) • v ≠ 0 := fun h => hne (sub_eq_zero.1 h)
  have hBz := mulVec_pos_of_pos hB hz hz0 i₁
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hσ, hρ', Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hBz
  have heq : w i₁ / v i₁ * (σ * v i₁) = σ * w i₁ := by
    rw [div_mul_eq_mul_div, div_eq_iff (hv i₁).ne']; ring
  linarith

/-- **Perron's theorem, existence, for primitive matrices**: a nonnegative matrix some positive power
of which has positive entries has a positive eigenvector at a positive eigenvalue (the positive
power's Perron vector, through `pos_eigen_unique`). Mathlib's `Matrix.IsPrimitive` is this premise;
its module is not compiled at the pin, so the premise is spelled out. -/
theorem exists_pos_eigen_of_primitive {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) {k : ℕ} (hk : 0 < k)
    (hpos : ∀ i j, 0 < (M ^ k) i j) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ M *ᵥ v = ρ • v := by
  obtain ⟨ρB, hρB, v, hv, hBv⟩ := exists_pos_eigen_of_pos hpos
  have hu_nonneg : ∀ i, 0 ≤ (M *ᵥ v) i := mulVec_nonneg' hM (fun i => (hv i).le)
  have comm : M ^ k *ᵥ (M *ᵥ v) = ρB • (M *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, ← pow_succ, pow_succ', ← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_smul]
  have hu0 : M *ᵥ v ≠ 0 := by
    intro h
    obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
    have hk' : M ^ k = M ^ (k - 1) * M := by rw [← pow_succ, Nat.sub_add_cancel hk]
    have h0 : M ^ k *ᵥ v = 0 := by rw [hk', ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
    have h2 := congrFun h0 i₀
    rw [hBv, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
    exact (mul_pos hρB (hv i₀)).ne' h2
  obtain ⟨_, c, hc, huc⟩ := pos_eigen_unique hpos hv hu_nonneg hu0 hBv comm
  exact ⟨c, hc, v, hv, huc⟩

/-- **Perron's theorem, uniqueness up to scale, for primitive matrices**: where `M` is nonnegative
and `M ^ k` has positive entries, every nonnegative nonzero eigenvector of `M` has the eigenvalue of
a positive one and is a positive multiple of it (`pos_eigen_unique` at `M ^ k`, then
`rate_eq_of_eigen`). No `0 < k` is needed for this half. -/
theorem pos_eigen_unique_of_primitive {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) {k : ℕ}
    (hpos : ∀ i j, 0 < (M ^ k) i j) {v w : ι → ℝ} (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 ≤ w i)
    (hw0 : w ≠ 0) {ρ σ : ℝ} (hρ : M *ᵥ v = ρ • v) (hσ : M *ᵥ w = σ • w) :
    σ = ρ ∧ ∃ c : ℝ, 0 < c ∧ w = c • v := by
  obtain ⟨_, c, hc, hwc⟩ :=
    pos_eigen_unique hpos hv hw hw0 (pow_mulVec_eigen hρ k) (pow_mulVec_eigen hσ k)
  have hwpos : ∀ i, 0 < w i := fun i => by
    rw [hwc, Pi.smul_apply, smul_eq_mul]; exact mul_pos hc (hv i)
  exact ⟨(rate_eq_of_eigen hM hwpos hσ).symm.trans (rate_eq_of_eigen hM hv hρ), c, hc, hwc⟩

/-- **Nonnegativity is needed**: the `1 × 1` matrix `-1` has `(-1) ^ 2 = 1` with positive entries,
and no positive eigenvector at a positive eigenvalue. -/
theorem primitive_needs_nonneg :
    (∀ i j : Fin 1, 0 < ((-1 : Matrix (Fin 1) (Fin 1) ℝ) ^ 2) i j) ∧
      ¬ ∃ ρ : ℝ, 0 < ρ ∧ ∃ v : Fin 1 → ℝ, (∀ i, 0 < v i) ∧
        (-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v = ρ • v := by
  refine ⟨fun i j => ?_, fun ⟨ρ, hρ, v, hv, h⟩ => ?_⟩
  · rw [neg_one_sq]; fin_cases i; fin_cases j; simp
  · have h0 := congrFun h 0
    rw [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h0
    linarith [mul_pos hρ (hv 0), hv 0]

/-- **The power must be positive**: the `1 × 1` zero matrix has `0 ^ 0 = 1` with positive entries,
and no positive eigenvector at a positive eigenvalue. -/
theorem primitive_needs_positive_power :
    (∀ i j : Fin 1, 0 < ((0 : Matrix (Fin 1) (Fin 1) ℝ) ^ 0) i j) ∧
      ¬ ∃ ρ : ℝ, 0 < ρ ∧ ∃ v : Fin 1 → ℝ, (∀ i, 0 < v i) ∧ (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v = ρ • v := by
  refine ⟨fun i j => ?_, fun ⟨ρ, hρ, v, hv, h⟩ => ?_⟩
  · fin_cases i; fin_cases j; simp
  · have h0 := congrFun h 0
    rw [Matrix.zero_mulVec, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h0
    nlinarith [hv 0]

/-- **The rate of a primitive web is its Perron root**: positive, with a positive eigenvector. -/
theorem primitive_rate_is_root {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) {k : ℕ} (hk : 0 < k)
    (hpos : ∀ i j, 0 < (M ^ k) i j) :
    0 < rate (step M) ∧ ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ M *ᵥ v = rate (step M) • v := by
  obtain ⟨ρ, hρ, v, hv, hMv⟩ := exists_pos_eigen_of_primitive hM hk hpos
  rw [rate_eq_of_eigen hM hv hMv]
  exact ⟨hρ, v, hv, hMv⟩

end Positive

/-! ## Numerical checks -/

/-- Juveniles and adults (`J' = 2 A`, `A' = J + A`): the rate is `2`, at the profile `(1, 1)`. -/
theorem leslie_rate : rate (step !![(0 : ℝ), 2; 1, 1]) = 2 :=
  rate_eq_of_eigen (v := fun _ => 1)
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num) (fun _ => one_pos)
    (by ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two])

/-- A step whose profile `(4, 4)` falls to `(3, 3)`: the rate is `3 / 4`. -/
theorem neumann_rate : rate (step !![(1 / 2 : ℝ), 1 / 4; 1 / 4, 1 / 2]) = 3 / 4 :=
  rate_eq_of_eigen (v := fun _ => 4)
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num) (fun _ => by norm_num)
    (by ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two])

/-- The golden step `!![2, 1; 1, 1]`, at the profile `((1 + √5) / 2, 1)`: the rate is `(3 + √5) / 2`. -/
theorem golden_rate : rate (step !![(2 : ℝ), 1; 1, 1]) = (3 + Real.sqrt 5) / 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  refine rate_eq_of_eigen (v := ![(1 + Real.sqrt 5) / 2, 1])
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num)
    (fun i => by fin_cases i; exacts [show (0 : ℝ) < (1 + Real.sqrt 5) / 2 by positivity, one_pos]) ?_
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> nlinarith [h5, hs]

end Becoming.Representation.Perron
