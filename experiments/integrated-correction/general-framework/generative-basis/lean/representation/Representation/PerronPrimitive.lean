import Representation.PerronGap
import Mathlib.Algebra.Ring.GeomSum

/-!
# Settling through a positive power

On a finite nonempty set of kinds, let a nonnegative real matrix have an entrywise positive
power at exponent `k > 0`. It has positive right and left eigenvectors at its positive rate `ρ`.
Each complete block
of `k` steps contracts the spread of the ratios by a factor bounded by `1 - n δ`, where
`δ` is the least entry of the divided power. The remaining steps cannot increase the spread.
The common limit is determined by a positive left eigenvector at the same eigenvalue.

For the complex generalized eigenvectors, the difference of powers factors through the
difference of the matrix and the scalar matrix. This carries each index of the generalized
eigenspace into the same index for the positive power.

Each of the three walls drops the premise that some power is entrywise positive.
The two-kind swap is the wall for settling. It fixes the ones on both sides, so it has the
positive left eigenvector, but the first ratio of `(1, -1)` alternates between one and minus one.
For the generalized Perron line, the two-kind identity fixes every complex vector, including
`(1, 0)` outside the line of the ones. For the positive left eigenvector, the matrix with
rows `(2, 0)` and `(1, 1)` doubles the ones, while its left eigenvectors at two vanish
in the second coordinate.

The swap has period two. More generally, for a finite nonempty irreducible nonnegative real
matrix, `Representation.PerronIrreducible` proves that the period is one exactly when some
positive exponent gives an entrywise positive power. With period `h` and rate `ρ`, the
eigenvalues of modulus `ρ` are exactly the `h` values `ρ ω` with `ω ^ h = 1`. Given a positive
right eigenvector at `ρ`, the complex generalized eigenspace at each such value is a line.
-/

open Matrix Filter Topology

namespace Becoming.Representation.PerronPrimitive

open Perron PerronGap

variable {ι : Type*} [Fintype ι]

/-- A nonnegative matrix whose rows sum to one preserves both endpoints as bounds
on every coordinate of a profile in `[lo, hi]`. -/
theorem range_preserved {P : Matrix ι ι ℝ} (hP : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j = 1) {f : ι → ℝ} {lo hi : ℝ}
    (hlo : ∀ j, lo ≤ f j) (hhi : ∀ j, f j ≤ hi) (i : ι) :
    lo ≤ (P *ᵥ f) i ∧ (P *ᵥ f) i ≤ hi := by
  have fixed (a : ℝ) : (P *ᵥ fun _ => a) i = a := by
    change ∑ j, P i j * a = a
    rw [← Finset.sum_mul, hrow, one_mul]
  exact ⟨(fixed lo).ge.trans (mulVec_mono' hP hlo i),
    (mulVec_mono' hP hhi i).trans (fixed hi).le⟩

/-- A nonnegative matrix whose rows sum to one sends a profile in `[lo, hi]` to one
whose coordinate differences are at most `hi - lo`. -/
theorem spread_nonincreasing {P : Matrix ι ι ℝ} (hP : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j = 1) {f : ι → ℝ} {lo hi : ℝ}
    (hlo : ∀ j, lo ≤ f j) (hhi : ∀ j, f j ≤ hi) (i j : ι) :
    (P *ᵥ f) i - (P *ᵥ f) j ≤ hi - lo := by
  simpa using spread_step hP hrow hlo hhi i j

variable [DecidableEq ι] [Nonempty ι]

/-- For a nonnegative matrix with an entrywise positive power at exponent `k > 0`,
a positive right eigenvector has a positive left eigenvector at the same eigenvalue. -/
theorem primitive_left_eigen {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) {k : ℕ}
    (hk : 0 < k) (hpos : ∀ i j, 0 < (M ^ k) i j) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    {ρ : ℝ} (hρ : M *ᵥ v = ρ • v) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ Mᵀ *ᵥ w = ρ • w := by
  have hT : ∀ i j, 0 < (Mᵀ ^ k) i j := by
    rw [← Matrix.transpose_pow]
    exact fun i j => hpos j i
  obtain ⟨-, w, hw, hTw⟩ := primitive_rate_is_root (M := Mᵀ) (fun i j => hM j i) hk hT
  rw [rate_transpose, rate_eq_of_eigen hM hv hρ] at hTw
  exact ⟨w, hw, hTw⟩

/-- Suppose a nonnegative matrix has a positive power at exponent `k > 0` and
positive right and left eigenvectors `v, w` at the same `ρ`. The divided power has an attained
positive minimum `δ`. At every time the ratios of a real profile initially in
`lo ≤ x / v ≤ hi` differ from the left ratio by at most `(1 - n δ) ^ (t / k) * (hi - lo)`
and converge to it. -/
theorem primitive_settles {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) {k : ℕ}
    (hk : 0 < k) (hpos : ∀ i j, 0 < (M ^ k) i j) {v w : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) {ρ : ℝ}
    (hρ : M *ᵥ v = ρ • v) (hwM : Mᵀ *ᵥ w = ρ • w) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ i j, δ ≤ divided (M ^ k) v (ρ ^ k) i j) ∧
      (∃ a b, δ = divided (M ^ k) v (ρ ^ k) a b) ∧
      ∀ (x : ι → ℝ) (lo hi : ℝ), (∀ j, lo ≤ x j / v j) → (∀ j, x j / v j ≤ hi) →
        (∀ (t : ℕ) (i : ι), |(M ^ t *ᵥ x) i / (ρ ^ t * v i) - (w ⬝ᵥ x) / (w ⬝ᵥ v)| ≤
          (1 - (Fintype.card ι : ℝ) * δ) ^ (t / k) * (hi - lo)) ∧
        ∀ i, Tendsto (fun t : ℕ => (M ^ t *ᵥ x) i / (ρ ^ t * v i)) atTop
          (𝓝 ((w ⬝ᵥ x) / (w ⬝ᵥ v))) := by
  have hρ0 : 0 < ρ := rate_eq_of_eigen hM hv hρ ▸ (primitive_rate_is_root hM hk hpos).1
  have hρk := pow_pos hρ0 k
  have hB := pow_mulVec_eigen hρ k
  have hwB : (M ^ k)ᵀ *ᵥ w = ρ ^ k • w := by
    rw [Matrix.transpose_pow, pow_mulVec_eigen hwM]
  obtain ⟨δ, hδ0, hδ, hab⟩ := exists_least_entry hpos hv hρk
  let s := 1 - (Fintype.card ι : ℝ) * δ
  have hs0 : 0 ≤ s := sub_nonneg.2 (card_mul_le_one hδ (divided_rowsum hv hρk hB))
  have hs1 : s < 1 := gap_factor_lt_one hδ0
  refine ⟨δ, hδ0, hδ, hab, fun x lo hi hlo hhi => ?_⟩
  have bound (t : ℕ) (i : ι) :
      |(M ^ t *ᵥ x) i / (ρ ^ t * v i) - (w ⬝ᵥ x) / (w ⬝ᵥ v)| ≤ s ^ (t / k) * (hi - lo) := by
    let r := t % k
    let q := t / k
    have htime : k * q + r = t := Nat.div_add_mod t k
    let y := (ρ ^ r)⁻¹ • (M ^ r *ᵥ x)
    have hnorm (j : ι) : y j / v j = (M ^ r *ᵥ x) j / (ρ ^ r * v j) := by
      simp [y, div_eq_mul_inv, mul_assoc, mul_comm]
    obtain ⟨a, ha⟩ := Finite.exists_min fun j => y j / v j
    obtain ⟨b, hb⟩ := Finite.exists_max fun j => y j / v j
    let P := divided (M ^ r) v (ρ ^ r)
    have hrem (j : ι) : y j / v j = (P *ᵥ fun l => x l / v l) j := by
      simpa only [pow_one, hnorm, P] using
        (ratio_eq (M := M ^ r) hv (pow_pos hρ0 r) 1 x j)
    have width : y b / v b - y a / v a ≤ hi - lo := by
      rw [hrem b, hrem a]
      exact spread_nonincreasing (divided_nonneg (pow_entry_nonneg hM r) hv (pow_pos hρ0 r))
        (divided_rowsum hv (pow_pos hρ0 r) (pow_mulVec_eigen hρ r)) hlo hhi b a
    obtain ⟨c, -, -, hc⟩ := settling hv hρk hB hδ0.le hδ y ha hb
    have ec := limit_is_left_ratio hv hρk hwB (dot_pos hv hw).ne' y
      (fun j => tendsto_of_geometric hs0 hs1 fun l => hc l j)
    have kept : w ⬝ᵥ y = w ⬝ᵥ x := by
      simp only [y, dotProduct_smul, dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_pow, pow_mulVec_eigen hwM, smul_dotProduct, smul_eq_mul]
      rw [inv_mul_cancel_left₀ (pow_ne_zero r hρ0.ne')]
    have advance : ((M ^ k) ^ q *ᵥ y) i / ((ρ ^ k) ^ q * v i) =
        (M ^ t *ᵥ x) i / (ρ ^ t * v i) := by
      have htρ : ρ ^ t = (ρ ^ k) ^ q * ρ ^ r := by rw [← pow_mul, ← pow_add, htime]
      dsimp only [y]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_mul, ← pow_add, htime,
        Pi.smul_apply, smul_eq_mul, htρ]
      simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    rw [← advance, ← kept, ← ec]
    exact (hc q i).trans (mul_le_mul_of_nonneg_left width (pow_nonneg hs0 q))
  have hq : Tendsto (fun t : ℕ => t / k) atTop atTop := (map_div_atTop_eq_nat k hk).le
  have lim : Tendsto (fun t : ℕ => s ^ (t / k) * (hi - lo)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1).comp hq).mul_const (hi - lo)
  exact ⟨bound, fun i => tendsto_sub_nhds_zero_iff.1
    (squeeze_zero_norm (fun t => (Real.norm_eq_abs _).le.trans (bound t i)) lim)⟩

/-- On a finite nonempty set, a nonnegative matrix with an entrywise positive power
at exponent `k > 0` admits a positive root, positive right and left eigenvectors and
an attained minimum of the divided power giving the full-sequence bound and limit. -/
theorem exists_primitive_settling {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {k : ℕ} (hk : 0 < k) (hpos : ∀ i j, 0 < (M ^ k) i j) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ v w : ι → ℝ, (∀ i, 0 < v i) ∧ M *ᵥ v = ρ • v ∧
      (∀ i, 0 < w i) ∧ Mᵀ *ᵥ w = ρ • w ∧
      ∃ δ : ℝ, 0 < δ ∧ (∀ i j, δ ≤ divided (M ^ k) v (ρ ^ k) i j) ∧
        (∃ a b, δ = divided (M ^ k) v (ρ ^ k) a b) ∧
        ∀ (x : ι → ℝ) (lo hi : ℝ), (∀ j, lo ≤ x j / v j) → (∀ j, x j / v j ≤ hi) →
          (∀ (t : ℕ) (i : ι), |(M ^ t *ᵥ x) i / (ρ ^ t * v i) - (w ⬝ᵥ x) / (w ⬝ᵥ v)| ≤
            (1 - (Fintype.card ι : ℝ) * δ) ^ (t / k) * (hi - lo)) ∧
          ∀ i, Tendsto (fun t : ℕ => (M ^ t *ᵥ x) i / (ρ ^ t * v i)) atTop
            (𝓝 ((w ⬝ᵥ x) / (w ⬝ᵥ v))) := by
  obtain ⟨hr, v, hv, hMv⟩ := primitive_rate_is_root hM hk hpos
  obtain ⟨w, hw, hTw⟩ := primitive_left_eigen hM hk hpos hv hMv
  exact ⟨_, hr, v, w, hv, hMv, hw, hTw, primitive_settles hM hk hpos hv hw hMv hTw⟩

/-- If `M ^ k` is entrywise positive and `M v = ρ v` for a positive real profile `v`,
every complex vector killed by the `m`-th power of `M - ρ I` is a multiple of `v`. -/
theorem primitive_generalized {M : Matrix ι ι ℝ} {k : ℕ} (hpos : ∀ i j, 0 < (M ^ k) i j)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) {ρ : ℝ} (hρ : M *ᵥ v = ρ • v)
    (m : ℕ) (u : ι → ℂ)
    (hu : (M.map ((↑) : ℝ → ℂ) - (ρ : ℂ) • (1 : Matrix ι ι ℂ)) ^ m *ᵥ u = 0) :
    ∃ c : ℂ, u = c • fun i => (v i : ℂ) := by
  apply (positive_simple hpos hv (pow_mulVec_eigen hρ k)).2.2.2 m u
  let A := M.map ((↑) : ℝ → ℂ)
  let B := (ρ : ℂ) • (1 : Matrix ι ι ℂ)
  let S := ∑ i ∈ Finset.range k, A ^ i * B ^ (k - 1 - i)
  have hAB : Commute A B := (Commute.one_right A).smul_right _
  have factor : S * (A - B) = A ^ k - B ^ k := hAB.geom_sum₂_mul k
  have hcomm : Commute S (A - B) := factor.trans (hAB.mul_geom_sum₂ k).symm
  have hmap : (M ^ k).map ((↑) : ℝ → ℂ) = A ^ k := Matrix.map_pow M Complex.ofRealHom k
  have hscalar : B ^ k = ((ρ ^ k : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    simp only [B, smul_pow, one_pow, Complex.ofReal_pow]
  rw [hmap, ← hscalar, ← factor, hcomm.mul_pow, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]

/-- The nonnegative swap fixes the ones on both sides and has no entrywise positive
power. From `(1, -1)` the first ratio is `(-1)^t` and has no real limit. -/
theorem swap_settling_wall :
    let v : Fin 2 → ℝ := fun _ => 1
    let x : Fin 2 → ℝ := ![1, -1]
    let ratio := fun t : ℕ => (swap2 ^ t *ᵥ x) 0 / ((1 : ℝ) ^ t * v 0)
    (∀ i j, 0 ≤ swap2 i j) ∧ (∀ i, 0 < v i) ∧ swap2 *ᵥ v = (1 : ℝ) • v ∧
      swap2ᵀ *ᵥ v = (1 : ℝ) • v ∧ (∀ k : ℕ, ¬ ∀ i j, 0 < (swap2 ^ k) i j) ∧
      (∀ i, -1 ≤ x i / v i ∧ x i / v i ≤ 1) ∧ (∀ t, ratio t = (-1 : ℝ) ^ t) ∧
      ¬ ∃ c : ℝ, Tendsto ratio atTop (𝓝 c) := by
  intro v x ratio
  obtain ⟨hnn, hright, -, -, -, -, hpow⟩ := swap_wall
  have hsymm : swap2ᵀ = swap2 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hx : swap2 *ᵥ x = (-1 : ℝ) • x := by
    ext i
    fin_cases i <;> norm_num [x, swap2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have orbit (t : ℕ) : ratio t = (-1 : ℝ) ^ t := by
    simp [ratio, pow_mulVec_eigen hx, x, v]
  refine ⟨hnn, fun _ => one_pos, hright, hsymm ▸ hright, hpow, ?_, orbit, ?_⟩
  · intro i
    fin_cases i <;> norm_num [x, v]
  · rintro ⟨c, hc⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hc 1 one_pos
    have he := hN (2 * N) (by omega)
    have ho := hN (2 * N + 1) (by omega)
    rw [Real.dist_eq, orbit, pow_mul] at he
    rw [Real.dist_eq, orbit, pow_succ, pow_mul] at ho
    norm_num at he ho
    linarith [(abs_lt.mp he).2, (abs_lt.mp ho).1]

/-- The real two-kind identity fixes the positive ones and has no positive power.
Its complexification fixes every vector. Already at index one the generalized eigenspace
contains `(1, 0)`, outside the complex line through the ones. -/
theorem identity_generalized_wall :
    let M := (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let v : Fin 2 → ℝ := fun _ => 1
    let A := M.map ((↑) : ℝ → ℂ)
    let u : Fin 2 → ℂ := ![1, 0]
    (∀ i, 0 < v i) ∧ M *ᵥ v = (1 : ℝ) • v ∧ (∀ k : ℕ, ¬ ∀ i j, 0 < (M ^ k) i j) ∧
      (∀ z : Fin 2 → ℂ, A *ᵥ z = z) ∧
      (A - (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 1 *ᵥ u = 0 ∧
      ¬ ∃ c : ℂ, u = c • fun i => (v i : ℂ) := by
  intro M v A u
  obtain ⟨-, hright, -, -, -, -, hzero, -⟩ := identity_wall
  have hA : A = 1 := Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  refine ⟨fun _ => one_pos, hright, fun k h => (h 0 1).ne' (hzero k), ?_, ?_, ?_⟩
  · intro z
    rw [hA, Matrix.one_mulVec]
  · simp [hA]
  · rintro ⟨c, hc⟩
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp [u, v] at h0 h1
    exact one_ne_zero (h0.trans h1.symm)

/-- The nonnegative matrix with rows `(2,0)` and `(1,1)` doubles the positive ones.
Every power has a zero upper-right entry, and every left eigenvector at two has
second coordinate zero, ruling out a positive left eigenvector there. -/
theorem triangular_left_eigen_wall :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 1, 1]
    let v : Fin 2 → ℝ := fun _ => 1
    (∀ i j, 0 ≤ M i j) ∧ (∀ i, 0 < v i) ∧ M *ᵥ v = (2 : ℝ) • v ∧
      (∀ k : ℕ, (M ^ k) 0 1 = 0) ∧
      (∀ w : Fin 2 → ℝ, Mᵀ *ᵥ w = (2 : ℝ) • w → w 1 = 0) ∧
      ¬ ∃ w : Fin 2 → ℝ, (∀ i, 0 < w i) ∧ Mᵀ *ᵥ w = (2 : ℝ) • w := by
  intro M v
  have vanish (w : Fin 2 → ℝ) (hw : Mᵀ *ᵥ w = (2 : ℝ) • w) : w 1 = 0 := by
    have h := congrFun hw 1
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply] at h
    linarith
  refine ⟨?_, fun _ => one_pos, ?_, ?_, vanish, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [M]
  · ext i
    fin_cases i <;> norm_num [M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih]
      simp [M]
  · rintro ⟨w, hw, heig⟩
    exact (hw 1).ne' (vanish w heig)

end Becoming.Representation.PerronPrimitive
