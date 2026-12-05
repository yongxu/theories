import Representation.Perron
import ObservationalChannels.ObservationalFidelity

/-!
# Dominance of the Perron root and the settling of `n` kinds

`Representation.Perron` gives a positive eigenvector `v` at a positive eigenvalue `ρ` for a matrix
with positive entries (`exists_pos_eigen_of_pos`) and for a nonnegative matrix with a positive power
(`exists_pos_eigen_of_primitive`), and bounds every complex eigenvalue by `ρ`
(`eigen_abs_le_rate`). Here one contraction gives the rest. Throughout, `ι` is a finite index type
with `n = Fintype.card ι` members.

* **Spread contraction** (`spread_step`, `spread_pow`). If every entry of `P` is at least `δ` and
  every row sums to one, then for every reading `f` with `m ≤ f ≤ M'` the image's spread is at most
  `(1 - n δ) (M' - m)`: `(P f) i - (P f) k ≤ (1 - n δ) (M' - m)`; after `t` steps, the factor is
  `(1 - n δ) ^ t`. No sign is asked of `δ`; `n δ ≤ 1` follows (`card_mul_le_one`). The same holds
  for complex readings, with the spread read as the greatest distance between two values
  (`complex_spread_step`, proved by turning the difference onto the real axis and calling
  `spread_step`).
* **Division by the eigenvector** (`divided`, `divided_rowsum`, `pow_mulVec_div`). Where
  `M v = ρ v` with `v` positive and `ρ > 0`, the matrix `M i j * v j / (ρ * v i)` has rows summing
  to one, its `t`-th power is `(M ^ t) i j * v j / (ρ ^ t * v i)`, and
  `(M ^ t x) i / ρ ^ t = v i * (P ^ t (x / v)) i`. Its least entry is positive where `M` is
  positive (`exists_least_entry`) and is at least `μ a / (ρ b)` where every entry of `M` is at least
  `μ ≥ 0` and `a ≤ v ≤ b` (`divided_entry_ge`), which is how a reader computes the gap.
* **Settling** (`stoch_settles`, `settling`, `settling_tendsto`, `limit_is_left_ratio`,
  `positive_settles`). The ratios `(M ^ t x) i / (ρ ^ t * v i)` have one common limit `c`, with
  `|ratio - c| ≤ (1 - n δ) ^ t (M' - m)` where `m ≤ x / v ≤ M'`. With a positive left eigenvector
  `w` (which exists for positive `M`, `exists_left_eigen`, through `rate_transpose`),
  `c = (w ⬝ᵥ x) / (w ⬝ᵥ v)`.
* **Strict dominance with a gap** (`eigen_gap`, `positive_gap`). Every complex eigenvalue `λ` with a
  nonzero eigenvector `u` has `λ = ρ` and `u` a multiple of `v`, or `‖λ‖ ≤ (1 - n δ) ρ`. Its
  premises are only the positive eigenvector `v` at `ρ > 0` and the lower bound `δ`; no sign is
  asked of `M`. With `v > 0` and `ρ > 0`, some `δ > 0` bounds every entry of the divided matrix
  exactly when every entry of `M` is positive (`exists_gap_iff_pos`). So the strict gap is the
  positive case, and the primitive case is reached through `M ^ k`.
* **Simplicity** (`root_eigenvectors`, `no_chain`, `no_chain_complex`, `root_generalized`,
  `root_generalized_pow`, `positive_simple`). For positive `M`: every complex eigenvector at `ρ` is a multiple of `v`;
  `M u - ρ u = v` has no real and no complex solution; and every complex `u` with
  `(M - ρ) ^ k u = 0` for some `k` is a multiple of `v` (`root_generalized` at index two, then
  `root_generalized_pow` by lowering the index). So the generalized eigenspace at `ρ` is the line
  through `v`. That this makes `ρ` a simple root of the
  characteristic polynomial is not proved here (no link to `Matrix.charpoly` is stated).
* **Primitive matrices** (`primitive_gap`, `primitive_strict`, `primitive_dominance`). Where
  `M v = ρ v` with `v` positive and `ρ > 0`, and every entry of the divided matrix of `M ^ k` at
  `ρ ^ k` is at least `δ`, every complex eigenvalue `λ ≠ ρ` has `‖λ‖ ^ k ≤ (1 - n δ) ρ ^ k`. Where
  `M ^ k` is positive the least such entry `δ` is positive (and at least `μ a / (ρ ^ k b)` by
  `divided_entry_ge`, `μ` a lower bound on the entries of `M ^ k`), so `‖λ‖ < ρ`. For nonnegative
  `M` with `k > 0` the positive eigenvector exists and `ρ` is the rate `rate (step M)`.
* **Walls** (`identity_wall`, `swap_wall`). Both are nonnegative with the ones as a positive
  eigenvector at `1`, which is their rate. The `2 × 2` identity has an eigenvector `(1, 0)` at `1`
  that is not a multiple of the ones, keeps `(1, 0)` for ever so its ratios have no common limit,
  and no `δ > 0` bounds its divided matrix: it breaks the premise `δ > 0` of `settling_tendsto` and
  `root_eigenvectors`. The `2 × 2` swap has the eigenvalue `-1` of modulus `1`, and no power of it
  is positive: it breaks the premise `M ^ k > 0` of `primitive_dominance`.
* **Forward form, a join** (`rowKernel`, `tvDist_eq_one_sub_overlap`, `doeblin_tv`,
  `doeblin_push_contracts`). Total variation is one minus the overlap `∑ min (μ y) (ν y)`; its
  one-point form is the stock `ObservationalFidelity.tvDist_le_one_sub_min`. So the same `δ` bounds
  the total-variation distance between any two rows by `1 - n δ`, and pushing two distributions
  forward contracts their distance by `1 - n δ`, through `ObservationalFidelity`'s
  `tvDist_pushKernel_dobrushin`. `spread_step` is the dual, backward form of the same contraction;
  the stock `DualityLifting.osc_stepOp_le_dobrushin` states that backward form with a
  total-variation premise, in a module outside the build, so it is cited and not called.

*Readings, marked as readings.* Dividing by `v` reads `n` kinds in their reproductive units; the
settling says that a web whose kinds all breed into all kinds forgets its start at the rate
`1 - n δ`, the `n`-kind form of the core's two-kind `ShareMixing.uniform_forgetting`. The walls are
the map's dichotomy: a web some power of which is positive forgets, and one that keeps its kinds
apart (the identity) or swaps them for ever (the swap) keeps where it started. That the core's
`ShareMixing.pool_gap` (the two-kind determinant law in counts) is a case of `spread_step` is a
recognition, not a stated theorem: the two measure the distance between shares differently (cross
gap over spread, against the spread of `x / v`).

The bound above leaves the second eigenvalue's exact modulus open. The generalized Perron line
does not state simplicity as a root of the characteristic polynomial.
For a finite nonempty irreducible nonnegative real matrix with rate `ρ` and return period `h`,
`Representation.PerronIrreducible` identifies the eigenvalues of modulus `ρ` as the `h` distinct
values `ρ ω` with `ω ^ h = 1`, and labels the kinds onto the residues modulo `h`, advancing
by one on every positive entry.

*Since proved, in `Representation.PerronPrimitive`.* For a nonnegative matrix with a positive
power: the ratios of the whole sequence settle to `(w ⬝ᵥ x) / (w ⬝ᵥ v)`, for positive right and
left eigenvectors `v`, `w` at one eigenvalue (`primitive_settles`), and every complex vector killed
by a power of `M - ρ` is a multiple of `v` (`primitive_generalized`).
-/

open Matrix Filter Topology

namespace Becoming.Representation.PerronGap

open Becoming.Representation.Perron

variable {ι : Type*} [Fintype ι]

/-! ## Spread contraction -/

/-- Where every entry of `P` is at least `δ` and the rows sum to one, `n δ ≤ 1`. -/
theorem card_mul_le_one [Nonempty ι] {P : Matrix ι ι ℝ} {δ : ℝ} (hδ : ∀ i j, δ ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j = 1) : (Fintype.card ι : ℝ) * δ ≤ 1 := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  calc (Fintype.card ι : ℝ) * δ = ∑ _j : ι, δ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ j, P i j := Finset.sum_le_sum fun j _ => hδ i j
    _ = 1 := hrow i

/-- The excess of a row over `δ` sums to `1 - n δ`. -/
theorem sum_excess {P : Matrix ι ι ℝ} {δ : ℝ} (hrow : ∀ i, ∑ j, P i j = 1) (i : ι) :
    ∑ j, (P i j - δ) = 1 - (Fintype.card ι : ℝ) * δ := by
  rw [Finset.sum_sub_distrib, hrow i]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A row read as its excess over `δ` plus `δ` times the total. -/
theorem mulVec_split (P : Matrix ι ι ℝ) (δ : ℝ) (f : ι → ℝ) (i : ι) :
    (P *ᵥ f) i = ∑ j, (P i j - δ) * f j + δ * ∑ j, f j := by
  simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  ring

/-- **Spread contraction, one step.** If every entry of `P` is at least `δ` and every row sums to
one, a reading between `m` and `M'` is carried to one whose values differ by at most
`(1 - n δ) (M' - m)`. -/
theorem spread_step {P : Matrix ι ι ℝ} {δ : ℝ} (hδ : ∀ i j, δ ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j = 1) {f : ι → ℝ} {m M' : ℝ} (hm : ∀ j, m ≤ f j) (hM : ∀ j, f j ≤ M')
    (i k : ι) :
    (P *ᵥ f) i - (P *ᵥ f) k ≤ (1 - (Fintype.card ι : ℝ) * δ) * (M' - m) := by
  have up : ∑ j, (P i j - δ) * f j ≤ (1 - (Fintype.card ι : ℝ) * δ) * M' :=
    calc ∑ j, (P i j - δ) * f j ≤ ∑ j, (P i j - δ) * M' :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM j) (sub_nonneg.2 (hδ i j))
      _ = (1 - (Fintype.card ι : ℝ) * δ) * M' := by rw [← Finset.sum_mul, sum_excess hrow i]
  have lo : (1 - (Fintype.card ι : ℝ) * δ) * m ≤ ∑ j, (P k j - δ) * f j :=
    calc (1 - (Fintype.card ι : ℝ) * δ) * m = ∑ j, (P k j - δ) * m := by
          rw [← Finset.sum_mul, sum_excess hrow k]
      _ ≤ ∑ j, (P k j - δ) * f j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hm j) (sub_nonneg.2 (hδ k j))
  have e : (1 - (Fintype.card ι : ℝ) * δ) * (M' - m) =
      (1 - (Fintype.card ι : ℝ) * δ) * M' - (1 - (Fintype.card ι : ℝ) * δ) * m := by ring
  rw [mulVec_split P δ f i, mulVec_split P δ f k, e]
  linarith

/-- **Spread contraction, `t` steps**: the factor is `(1 - n δ) ^ t`. -/
theorem spread_pow [DecidableEq ι] {P : Matrix ι ι ℝ} {δ : ℝ}
    (hδ : ∀ i j, δ ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) {f : ι → ℝ} {m M' : ℝ}
    (hm : ∀ j, m ≤ f j) (hM : ∀ j, f j ≤ M') :
    ∀ (t : ℕ) (i k : ι),
      (P ^ t *ᵥ f) i - (P ^ t *ᵥ f) k ≤ (1 - (Fintype.card ι : ℝ) * δ) ^ t * (M' - m) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · intro t i
    exact (IsEmpty.false i).elim
  have hs : 0 ≤ 1 - (Fintype.card ι : ℝ) * δ := sub_nonneg.2 (card_mul_le_one hδ hrow)
  intro t
  induction t with
  | zero =>
    intro i k
    rw [pow_zero, pow_zero, Matrix.one_mulVec, one_mul]
    linarith [hM i, hm k]
  | succ t ih =>
    intro i k
    obtain ⟨a, ha⟩ := Finite.exists_min (P ^ t *ᵥ f)
    obtain ⟨b, hb⟩ := Finite.exists_max (P ^ t *ᵥ f)
    have e : P ^ (t + 1) *ᵥ f = P *ᵥ (P ^ t *ᵥ f) := by rw [Matrix.mulVec_mulVec, ← pow_succ']
    rw [e]
    calc (P *ᵥ (P ^ t *ᵥ f)) i - (P *ᵥ (P ^ t *ᵥ f)) k
        ≤ (1 - (Fintype.card ι : ℝ) * δ) * ((P ^ t *ᵥ f) b - (P ^ t *ᵥ f) a) :=
          spread_step hδ hrow ha hb i k
      _ ≤ (1 - (Fintype.card ι : ℝ) * δ) * ((1 - (Fintype.card ι : ℝ) * δ) ^ t * (M' - m)) :=
          mul_le_mul_of_nonneg_left (ih b a) hs
      _ = (1 - (Fintype.card ι : ℝ) * δ) ^ (t + 1) * (M' - m) := by rw [pow_succ']; ring

/-- **Spread contraction for complex readings.** If every entry of the real matrix `P` is at least
`δ`, its rows sum to one, and any two values of the complex reading `z` are within `D`, then any
two values of `P z` are within `(1 - n δ) D`. The difference is turned onto the real axis and
`spread_step` is applied to the real part of the turned reading. -/
theorem complex_spread_step [Nonempty ι] {P : Matrix ι ι ℝ} {δ : ℝ} (hδ : ∀ i j, δ ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j = 1) (z : ι → ℂ) {D : ℝ} (hD : ∀ j l, ‖z j - z l‖ ≤ D) (i k : ι) :
    ‖(P.map ((↑) : ℝ → ℂ) *ᵥ z) i - (P.map ((↑) : ℝ → ℂ) *ᵥ z) k‖ ≤
      (1 - (Fintype.card ι : ℝ) * δ) * D := by
  have hs : 0 ≤ 1 - (Fintype.card ι : ℝ) * δ := sub_nonneg.2 (card_mul_le_one hδ hrow)
  obtain ⟨d, hd⟩ : ∃ d, d = (P.map ((↑) : ℝ → ℂ) *ᵥ z) i - (P.map ((↑) : ℝ → ℂ) *ᵥ z) k :=
    ⟨_, rfl⟩
  rw [← hd]
  by_cases hd0 : d = 0
  · rw [hd0, norm_zero]
    exact mul_nonneg hs ((norm_nonneg _).trans (hD i i))
  have hdn : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 hd0
  have hdn' : ((‖d‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hdn
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (starRingEnd ℂ) d / (‖d‖ : ℂ) := ⟨_, rfl⟩
  have hcn : ‖c‖ = 1 := by
    rw [hc, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self hdn]
  have hcd : c * d = (‖d‖ : ℂ) := by
    rw [hc, div_mul_eq_mul_div, Complex.conj_mul', pow_two, mul_div_assoc, div_self hdn', mul_one]
  have hPg : ∀ i', (P *ᵥ fun j => (c * z j).re) i' = (c * (P.map ((↑) : ℝ → ℂ) *ᵥ z) i').re :=
    fun i' => by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show c * ((P i' j : ℂ) * z j) = (P i' j : ℂ) * (c * z j) by ring, Complex.re_ofReal_mul]
  obtain ⟨a, ha⟩ := Finite.exists_min fun j => (c * z j).re
  obtain ⟨b, hb⟩ := Finite.exists_max fun j => (c * z j).re
  have step := spread_step (f := fun j => (c * z j).re) hδ hrow ha hb i k
  rw [hPg, hPg, ← Complex.sub_re, ← mul_sub, ← hd, hcd, Complex.ofReal_re] at step
  have width : (c * z b).re - (c * z a).re ≤ D :=
    calc (c * z b).re - (c * z a).re = (c * (z b - z a)).re := by rw [mul_sub, Complex.sub_re]
      _ ≤ ‖c * (z b - z a)‖ := Complex.re_le_norm _
      _ = ‖z b - z a‖ := by rw [norm_mul, hcn, one_mul]
      _ ≤ D := hD b a
  exact step.trans (mul_le_mul_of_nonneg_left width hs)

/-! ## Division by the eigenvector -/

/-- The matrix `M i j * v j / (ρ * v i)`: `M` read in the units of the eigenvector `v`. -/
noncomputable def divided (M : Matrix ι ι ℝ) (v : ι → ℝ) (ρ : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => M i j * v j / (ρ * v i)

omit [Fintype ι] in
theorem divided_apply (M : Matrix ι ι ℝ) (v : ι → ℝ) (ρ : ℝ) (i j : ι) :
    divided M v ρ i j = M i j * v j / (ρ * v i) := rfl

/-- **The divided matrix is stochastic**: where `M v = ρ v` with `v` positive and `ρ > 0`, its rows
sum to one. -/
theorem divided_rowsum {M : Matrix ι ι ℝ} {v : ι → ℝ} (hv : ∀ i, 0 < v i) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : M *ᵥ v = ρ • v) (i : ι) : ∑ j, divided M v ρ i j = 1 := by
  have h := congrFun hρ i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  simp only [divided_apply]
  rw [← Finset.sum_div, h]
  exact div_self (mul_pos hρ0 (hv i)).ne'

omit [Fintype ι] in
/-- The divided matrix is nonnegative where `M` is. -/
theorem divided_nonneg {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    {ρ : ℝ} (hρ0 : 0 < ρ) (i j : ι) : 0 ≤ divided M v ρ i j := by
  rw [divided_apply]
  exact div_nonneg (mul_nonneg (hM i j) (hv j).le) (mul_pos hρ0 (hv i)).le

omit [Fintype ι] in
/-- **A computable lower bound on the least entry**: where every entry of `M` is at least `μ ≥ 0`
and `a ≤ v ≤ b` with `a > 0`, every entry of the divided matrix is at least `μ a / (ρ b)`. -/
theorem divided_entry_ge {M : Matrix ι ι ℝ} {v : ι → ℝ} {ρ : ℝ} (hρ0 : 0 < ρ) {μ a b : ℝ}
    (hμ0 : 0 ≤ μ) (hμ : ∀ i j, μ ≤ M i j) (ha : 0 < a) (hva : ∀ i, a ≤ v i) (hvb : ∀ i, v i ≤ b)
    (i j : ι) : μ * a / (ρ * b) ≤ divided M v ρ i j := by
  rw [divided_apply]
  have hMij : 0 ≤ M i j := hμ0.trans (hμ i j)
  exact div_le_div₀ (mul_nonneg hMij (ha.le.trans (hva j))) (mul_le_mul (hμ i j) (hva j) ha.le hMij)
    (mul_pos hρ0 (ha.trans_le (hva i))) (mul_le_mul_of_nonneg_left (hvb i) hρ0.le)

/-- For a positive `M` the least entry of the divided matrix is positive. -/
theorem exists_least_entry [Nonempty ι] {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 < M i j) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) {ρ : ℝ} (hρ0 : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ i j, δ ≤ divided M v ρ i j) ∧ ∃ a b, δ = divided M v ρ a b := by
  obtain ⟨⟨a, b⟩, hab⟩ := Finite.exists_min fun p : ι × ι => divided M v ρ p.1 p.2
  refine ⟨divided M v ρ a b, ?_, fun i j => hab (i, j), a, b, rfl⟩
  rw [divided_apply]
  exact div_pos (mul_pos (hM a b) (hv b)) (mul_pos hρ0 (hv a))

/-- **The gap is the positive case**: with `v > 0` and `ρ > 0`, some `δ > 0` bounds every entry of
the divided matrix exactly when every entry of `M` is positive. -/
theorem exists_gap_iff_pos [Nonempty ι] {M : Matrix ι ι ℝ} {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    {ρ : ℝ} (hρ0 : 0 < ρ) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ i j, δ ≤ divided M v ρ i j) ↔ ∀ i j, 0 < M i j := by
  refine ⟨fun ⟨δ, hδ0, hδ⟩ i j => ?_, fun hM => ?_⟩
  · have h := hδ0.trans_le (hδ i j)
    rw [divided_apply] at h
    have h2 := (div_pos_iff_of_pos_right (mul_pos hρ0 (hv i))).1 h
    exact (mul_pos_iff_of_pos_right (hv j)).1 h2
  · obtain ⟨δ, hδ0, hδ, -⟩ := exists_least_entry hM hv hρ0
    exact ⟨δ, hδ0, hδ⟩

/-- For positive `M` and positive `v`, an eigenvalue at `v` is positive. -/
theorem root_pos_of_pos [Nonempty ι] {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 < M i j) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) {ρ : ℝ} (hρ : M *ᵥ v = ρ • v) : 0 < ρ := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have h := mulVec_pos_of_pos hM (fun j => (hv j).le) (fun h0 => (hv i).ne' (congrFun h0 i)) i
  rw [hρ, Pi.smul_apply, smul_eq_mul] at h
  by_contra hneg
  nlinarith [hv i, not_lt.1 hneg]

variable [DecidableEq ι]

/-- The powers of the divided matrix are the divided powers. -/
theorem divided_pow_apply {M : Matrix ι ι ℝ} {v : ι → ℝ} (hv : ∀ i, 0 < v i) {ρ : ℝ}
    (hρ0 : 0 < ρ) : ∀ (t : ℕ) (i j : ι),
      (divided M v ρ ^ t) i j = (M ^ t) i j * v j / (ρ ^ t * v i)
  | 0, i, j => by
    simp only [pow_zero, Matrix.one_apply]
    split_ifs with h
    · subst h
      simp only [one_mul]
      rw [div_self (hv i).ne']
    · simp
  | t + 1, i, j => by
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [divided_pow_apply hv hρ0 t i k, divided_apply]
    have := (hv i).ne'
    have := (hv k).ne'
    have := hρ0.ne'
    field_simp
    try ring

/-- **Division by the eigenvector**: `(M ^ t x) i / ρ ^ t = v i * (P ^ t (x / v)) i`, with `P` the
divided matrix. -/
theorem pow_mulVec_div {M : Matrix ι ι ℝ} {v : ι → ℝ} (hv : ∀ i, 0 < v i) {ρ : ℝ} (hρ0 : 0 < ρ)
    (t : ℕ) (x : ι → ℝ) (i : ι) :
    (M ^ t *ᵥ x) i / ρ ^ t = v i * (divided M v ρ ^ t *ᵥ fun j => x j / v j) i := by
  simp only [Matrix.mulVec, dotProduct, divided_pow_apply hv hρ0, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := (hv i).ne'
  have := (hv j).ne'
  have := hρ0.ne'
  field_simp
  try ring

/-- The ratio `(M ^ t x) i / (ρ ^ t * v i)` is the `t`-th power of the divided matrix applied to
`x / v`. -/
theorem ratio_eq {M : Matrix ι ι ℝ} {v : ι → ℝ} (hv : ∀ i, 0 < v i) {ρ : ℝ} (hρ0 : 0 < ρ)
    (t : ℕ) (x : ι → ℝ) (i : ι) :
    (M ^ t *ᵥ x) i / (ρ ^ t * v i) = (divided M v ρ ^ t *ᵥ fun j => x j / v j) i := by
  rw [← div_div, pow_mulVec_div hv hρ0, mul_div_cancel_left₀ _ (hv i).ne']

/-! ## Settling -/

/-- **A stochastic matrix with entries at least `δ ≥ 0` settles every reading.** For `g` between
`m` and `M'`, there is one `c` between `m` and `M'` with `|(P ^ t g) i - c| ≤ (1 - n δ) ^ t (M' - m)`
for every `t` and `i`. The least value of `P ^ t g` rises and the greatest falls; `c` is the
supremum of the least values (classical: a bounded monotone sequence of reals). -/
theorem stoch_settles [Nonempty ι] {P : Matrix ι ι ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ i j, δ ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) {g : ι → ℝ} {m M' : ℝ}
    (hm : ∀ j, m ≤ g j) (hM : ∀ j, g j ≤ M') :
    ∃ c, m ≤ c ∧ c ≤ M' ∧ ∀ (t : ℕ) (i : ι),
      |(P ^ t *ᵥ g) i - c| ≤ (1 - (Fintype.card ι : ℝ) * δ) ^ t * (M' - m) := by
  have hP : ∀ i j, 0 ≤ P i j := fun i j => hδ0.trans (hδ i j)
  have ystep : ∀ t : ℕ, P ^ (t + 1) *ᵥ g = P *ᵥ (P ^ t *ᵥ g) := fun t => by
    rw [Matrix.mulVec_mulVec, ← pow_succ']
  have avg_ge : ∀ (f : ι → ℝ) (a : ℝ), (∀ j, a ≤ f j) → ∀ i, a ≤ (P *ᵥ f) i := fun f a h i =>
    calc a = ∑ j, P i j * a := by rw [← Finset.sum_mul, hrow i, one_mul]
      _ ≤ ∑ j, P i j * f j := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hP i j)
  have avg_le : ∀ (f : ι → ℝ) (a : ℝ), (∀ j, f j ≤ a) → ∀ i, (P *ᵥ f) i ≤ a := fun f a h i =>
    calc (P *ᵥ f) i = ∑ j, P i j * f j := rfl
      _ ≤ ∑ j, P i j * a := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hP i j)
      _ = a := by rw [← Finset.sum_mul, hrow i, one_mul]
  obtain ⟨lo, hlo⟩ : ∃ lo : ℕ → ℝ, lo = fun t => ⨅ i, (P ^ t *ᵥ g) i := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi : ℕ → ℝ, hi = fun t => ⨆ i, (P ^ t *ᵥ g) i := ⟨_, rfl⟩
  have lo_le : ∀ t i, lo t ≤ (P ^ t *ᵥ g) i := fun t i => by
    rw [hlo]; exact ciInf_le (Set.finite_range _).bddBelow i
  have le_hi : ∀ t i, (P ^ t *ᵥ g) i ≤ hi t := fun t i => by
    rw [hhi]; exact le_ciSup (Set.finite_range _).bddAbove i
  have le_lo : ∀ t a, (∀ i, a ≤ (P ^ t *ᵥ g) i) → a ≤ lo t := fun t a h => by
    rw [hlo]; exact le_ciInf h
  have hi_le : ∀ t a, (∀ i, (P ^ t *ᵥ g) i ≤ a) → hi t ≤ a := fun t a h => by
    rw [hhi]; exact ciSup_le h
  have lo_mono : Monotone lo := monotone_nat_of_le_succ fun t =>
    le_lo (t + 1) _ fun i => by rw [ystep]; exact avg_ge _ _ (lo_le t) i
  have hi_anti : Antitone hi := antitone_nat_of_succ_le fun t =>
    hi_le (t + 1) _ fun i => by rw [ystep]; exact avg_le _ _ (le_hi t) i
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have lo_le_hi : ∀ s t, lo s ≤ hi t := fun s t =>
    (lo_mono (le_max_left s t)).trans
      ((lo_le _ i₀).trans ((le_hi _ i₀).trans (hi_anti (le_max_right s t))))
  have width : ∀ t, hi t - lo t ≤ (1 - (Fintype.card ι : ℝ) * δ) ^ t * (M' - m) := fun t => by
    have h1 : ∀ i, (P ^ t *ᵥ g) i ≤ lo t + (1 - (Fintype.card ι : ℝ) * δ) ^ t * (M' - m) :=
      fun i => by
        have : (P ^ t *ᵥ g) i - (1 - (Fintype.card ι : ℝ) * δ) ^ t * (M' - m) ≤ lo t :=
          le_lo t _ fun k => by linarith [spread_pow hδ hrow hm hM t i k]
        linarith
    linarith [hi_le t _ h1]
  have bdd : BddAbove (Set.range lo) := ⟨hi 0, by rintro _ ⟨s, rfl⟩; exact lo_le_hi s 0⟩
  have lo_le_c : ∀ t, lo t ≤ ⨆ s, lo s := fun t => le_ciSup bdd t
  have c_le_hi : ∀ t, (⨆ s, lo s) ≤ hi t := fun t => ciSup_le fun s => lo_le_hi s t
  refine ⟨⨆ s, lo s, ?_, ?_, fun t i => ?_⟩
  · refine le_trans (le_lo 0 m fun i => ?_) (lo_le_c 0)
    rw [pow_zero, Matrix.one_mulVec]; exact hm i
  · refine le_trans (c_le_hi 0) (hi_le 0 M' fun i => ?_)
    rw [pow_zero, Matrix.one_mulVec]; exact hM i
  · rw [abs_sub_le_iff]
    constructor
    · linarith [le_hi t i, lo_le_c t, width t]
    · linarith [lo_le t i, c_le_hi t, width t]

/-- **Settling of `n` kinds, with its rate.** Where `M v = ρ v` with `v` positive and `ρ > 0`, and
every entry of the divided matrix is at least `δ ≥ 0`: for every `x` with `m ≤ x / v ≤ M'`, the
ratios `(M ^ t x) i / (ρ ^ t * v i)` have one common `c`, between `m` and `M'`, from which they
differ by at most `(1 - n δ) ^ t (M' - m)`. Through `stoch_settles` and `ratio_eq`. -/
theorem settling [Nonempty ι] {M : Matrix ι ι ℝ} {v : ι → ℝ} (hv : ∀ i, 0 < v i) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : M *ᵥ v = ρ • v) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ i j, δ ≤ divided M v ρ i j)
    (x : ι → ℝ) {m M' : ℝ} (hm : ∀ j, m ≤ x j / v j) (hM : ∀ j, x j / v j ≤ M') :
    ∃ c, m ≤ c ∧ c ≤ M' ∧ ∀ (t : ℕ) (i : ι),
      |(M ^ t *ᵥ x) i / (ρ ^ t * v i) - c| ≤ (1 - (Fintype.card ι : ℝ) * δ) ^ t * (M' - m) := by
  obtain ⟨c, hmc, hcM, hc⟩ := stoch_settles hδ0 hδ (divided_rowsum hv hρ0 hρ) hm hM
  exact ⟨c, hmc, hcM, fun t i => by rw [ratio_eq hv hρ0]; exact hc t i⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A geometric bound gives convergence. -/
theorem tendsto_of_geometric {f : ℕ → ℝ} {c s D : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (h : ∀ t, |f t - c| ≤ s ^ t * D) : Tendsto f atTop (𝓝 c) := by
  have h0 : Tendsto (fun t : ℕ => s ^ t * D) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1).mul_const D
  exact tendsto_sub_nhds_zero_iff.1
    (squeeze_zero_norm (fun t => by rw [Real.norm_eq_abs]; exact h t) h0)

omit [DecidableEq ι] in
theorem gap_factor_lt_one [Nonempty ι] {δ : ℝ} (hδ : 0 < δ) :
    1 - (Fintype.card ι : ℝ) * δ < 1 := by
  have := mul_pos (Nat.cast_pos.2 (Fintype.card_pos (α := ι))) hδ
  linarith

/-- **The ratios converge** where the least entry of the divided matrix is positive. -/
theorem settling_tendsto [Nonempty ι] {M : Matrix ι ι ℝ} {v : ι → ℝ} (hv : ∀ i, 0 < v i) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : M *ᵥ v = ρ • v) {δ : ℝ} (hδ0 : 0 < δ) (hδ : ∀ i j, δ ≤ divided M v ρ i j)
    (x : ι → ℝ) :
    ∃ c, ∀ i, Tendsto (fun t : ℕ => (M ^ t *ᵥ x) i / (ρ ^ t * v i)) atTop (𝓝 c) := by
  obtain ⟨a, ha⟩ := Finite.exists_min fun j => x j / v j
  obtain ⟨b, hb⟩ := Finite.exists_max fun j => x j / v j
  obtain ⟨c, -, -, hc⟩ := settling hv hρ0 hρ hδ0.le hδ x ha hb
  exact ⟨c, fun i => tendsto_of_geometric
    (sub_nonneg.2 (card_mul_le_one hδ (divided_rowsum hv hρ0 hρ))) (gap_factor_lt_one hδ0)
    fun t => hc t i⟩

/-- **The limit is read off the left eigenvector**: where `Mᵀ w = ρ w` and `w ⬝ᵥ v ≠ 0`, a common
limit `c` of the ratios is `(w ⬝ᵥ x) / (w ⬝ᵥ v)`. The weighted total `w ⬝ᵥ (M ^ t x) / ρ ^ t` does
not move (through `pow_mulVec_eigen` at `Mᵀ`). -/
theorem limit_is_left_ratio {M : Matrix ι ι ℝ} {v w : ι → ℝ} (hv : ∀ i, 0 < v i) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hw : Mᵀ *ᵥ w = ρ • w) (hwv : w ⬝ᵥ v ≠ 0) (x : ι → ℝ) {c : ℝ}
    (hc : ∀ i, Tendsto (fun t : ℕ => (M ^ t *ᵥ x) i / (ρ ^ t * v i)) atTop (𝓝 c)) :
    c = (w ⬝ᵥ x) / (w ⬝ᵥ v) := by
  have kept : ∀ t : ℕ, ∑ i, w i * v i * ((M ^ t *ᵥ x) i / (ρ ^ t * v i)) = w ⬝ᵥ x := fun t => by
    have hρt : ρ ^ t ≠ 0 := pow_ne_zero t hρ0.ne'
    have hdot : w ⬝ᵥ (M ^ t *ᵥ x) = ρ ^ t * (w ⬝ᵥ x) := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_pow,
        pow_mulVec_eigen hw t, smul_dotProduct, smul_eq_mul]
    have term : ∀ i, w i * v i * ((M ^ t *ᵥ x) i / (ρ ^ t * v i)) = w i * (M ^ t *ᵥ x) i / ρ ^ t :=
      fun i => by
        have := (hv i).ne'
        field_simp
    rw [Finset.sum_congr rfl fun i _ => term i, ← Finset.sum_div]
    change w ⬝ᵥ (M ^ t *ᵥ x) / ρ ^ t = w ⬝ᵥ x
    rw [hdot, mul_div_cancel_left₀ _ hρt]
  have lim : Tendsto (fun t : ℕ => ∑ i, w i * v i * ((M ^ t *ᵥ x) i / (ρ ^ t * v i))) atTop
      (𝓝 (∑ i, w i * v i * c)) :=
    tendsto_finsetSum _ fun i _ => (hc i).const_mul _
  simp only [kept] at lim
  have e := tendsto_nhds_unique tendsto_const_nhds lim
  rw [← Finset.sum_mul] at e
  rw [eq_div_iff hwv, e, mul_comm]
  rfl

/-- **A positive matrix has a positive left eigenvector at its Perron root** (`Mᵀ w = ρ w`): the
transpose's Perron vector, whose eigenvalue is `ρ` through `rate_transpose`. -/
theorem exists_left_eigen [Nonempty ι] {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 < M i j) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) {ρ : ℝ} (hρ : M *ᵥ v = ρ • v) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ Mᵀ *ᵥ w = ρ • w := by
  obtain ⟨σ, -, w, hw, hMw⟩ := exists_pos_eigen_of_pos (B := Mᵀ) fun i j => hM j i
  have e : σ = ρ := by
    rw [← rate_eq_of_eigen (M := Mᵀ) (fun i j => (hM j i).le) hw hMw, rate_transpose,
      rate_eq_of_eigen (fun i j => (hM i j).le) hv hρ]
  exact ⟨w, hw, e ▸ hMw⟩

omit [DecidableEq ι] in
theorem dot_pos {v w : ι → ℝ} [Nonempty ι] (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) :
    0 < w ⬝ᵥ v :=
  Finset.sum_pos (fun i _ => mul_pos (hw i) (hv i)) Finset.univ_nonempty

/-- **Settling of a positive matrix, in full.** A matrix with positive entries has a Perron root
`ρ > 0`, positive right and left eigenvectors `v`, `w` at it, and a positive least entry `δ` of its
divided matrix, such that for every `x` with `m ≤ x / v ≤ M'` the ratios
`(M ^ t x) i / (ρ ^ t * v i)` are within `(1 - n δ) ^ t (M' - m)` of `(w ⬝ᵥ x) / (w ⬝ᵥ v)`, and so
converge to it. -/
theorem positive_settles [Nonempty ι] {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 < M i j) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ v w : ι → ℝ, (∀ i, 0 < v i) ∧ M *ᵥ v = ρ • v ∧ (∀ i, 0 < w i) ∧
      Mᵀ *ᵥ w = ρ • w ∧ ∃ δ : ℝ, 0 < δ ∧ (∀ i j, δ ≤ divided M v ρ i j) ∧
        ∀ (x : ι → ℝ) (m M' : ℝ), (∀ j, m ≤ x j / v j) → (∀ j, x j / v j ≤ M') →
          (∀ (t : ℕ) (i : ι), |(M ^ t *ᵥ x) i / (ρ ^ t * v i) - (w ⬝ᵥ x) / (w ⬝ᵥ v)| ≤
            (1 - (Fintype.card ι : ℝ) * δ) ^ t * (M' - m)) ∧
          ∀ i, Tendsto (fun t : ℕ => (M ^ t *ᵥ x) i / (ρ ^ t * v i)) atTop
            (𝓝 ((w ⬝ᵥ x) / (w ⬝ᵥ v))) := by
  obtain ⟨ρ, hρ0, v, hv, hρ⟩ := exists_pos_eigen_of_pos hM
  obtain ⟨w, hw, hwM⟩ := exists_left_eigen hM hv hρ
  obtain ⟨δ, hδ0, hδ, -⟩ := exists_least_entry hM hv hρ0
  refine ⟨ρ, hρ0, v, w, hv, hρ, hw, hwM, δ, hδ0, hδ, fun x m M' hm hM' => ?_⟩
  obtain ⟨c, -, -, hc⟩ := settling hv hρ0 hρ hδ0.le hδ x hm hM'
  have hs0 := sub_nonneg.2 (card_mul_le_one hδ (divided_rowsum hv hρ0 hρ))
  have lim : ∀ i, Tendsto (fun t : ℕ => (M ^ t *ᵥ x) i / (ρ ^ t * v i)) atTop (𝓝 c) := fun i =>
    tendsto_of_geometric hs0 (gap_factor_lt_one hδ0) fun t => hc t i
  have e := limit_is_left_ratio hv hρ0 hwM (dot_pos hv hw).ne' x lim
  rw [← e]
  exact ⟨hc, lim⟩

/-! ## Strict dominance with a gap, and simplicity -/

omit [DecidableEq ι] in
/-- **Strict dominance with a gap.** Where `M v = ρ v` with `v` positive and `ρ > 0`, and every
entry of the divided matrix is at least `δ`: every complex eigenvalue `λ` of `M` with a nonzero
eigenvector `u` has `λ = ρ` with `u` a multiple of `v`, or `‖λ‖ ≤ (1 - n δ) ρ`. The reading
`u / v` is an eigenvector of the divided matrix at `λ / ρ`; `complex_spread_step` shrinks its
greatest difference by `1 - n δ`, so either that difference is zero (and `u / v` is constant) or
`‖λ / ρ‖ ≤ 1 - n δ`. No sign is asked of `M`; some `δ > 0` exists exactly when `M` is positive
(`exists_gap_iff_pos`), and the primitive case is this theorem at `M ^ k` (`primitive_gap`). -/
theorem eigen_gap {M : Matrix ι ι ℝ} {v : ι → ℝ} (hv : ∀ i, 0 < v i) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : M *ᵥ v = ρ • v) {δ : ℝ} (hδ : ∀ i j, δ ≤ divided M v ρ i j) {lam : ℂ}
    {u : ι → ℂ} (hu : u ≠ 0) (h : M.map ((↑) : ℝ → ℂ) *ᵥ u = lam • u) :
    (lam = ρ ∧ ∃ c : ℂ, u = c • fun i => (v i : ℂ)) ∨
      ‖lam‖ ≤ (1 - (Fintype.card ι : ℝ) * δ) * ρ := by
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 hu
  haveI : Nonempty ι := ⟨i₀⟩
  have hrow := divided_rowsum hv hρ0 hρ
  have hvC : ∀ j, (v j : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.2 (hv j).ne'
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ0.ne'
  obtain ⟨z, hz⟩ : ∃ z : ι → ℂ, ∀ j, z j = u j / v j := ⟨_, fun _ => rfl⟩
  have huz : ∀ j, u j = z j * v j := fun j => by rw [hz j, div_mul_cancel₀ _ (hvC j)]
  have hPz : ∀ i, ((divided M v ρ).map ((↑) : ℝ → ℂ) *ᵥ z) i = lam / ρ * z i := by
    intro i
    have hi := congrFun h i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    have term : ∀ j, ((divided M v ρ i j : ℝ) : ℂ) * z j = (M i j : ℂ) * u j / (ρ * v i) :=
      fun j => by
        rw [divided_apply, hz j]
        have := hvC i
        have := hvC j
        push_cast
        field_simp
    rw [Finset.sum_congr rfl fun j _ => term j, ← Finset.sum_div, hi, hz i, div_mul_div_comm]
  obtain ⟨⟨a, b⟩, hab⟩ := Finite.exists_max fun p : ι × ι => ‖z p.1 - z p.2‖
  have hD : ∀ j l, ‖z j - z l‖ ≤ ‖z a - z b‖ := fun j l => hab (j, l)
  have step := complex_spread_step hδ hrow z hD a b
  rw [hPz, hPz, ← mul_sub, norm_mul] at step
  by_cases hD0 : ‖z a - z b‖ = 0
  · left
    have hconst : ∀ j, z j = z a := fun j => by
      have := hD j a
      rw [hD0] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    have hu' : u = z a • fun i => (v i : ℂ) := by
      funext j
      rw [huz j, hconst j, Pi.smul_apply, smul_eq_mul]
    have hza : z a ≠ 0 := fun h0 => hu (by rw [hu', h0, zero_smul])
    have hsum : ((divided M v ρ).map ((↑) : ℝ → ℂ) *ᵥ z) a = z a := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      have t : ∀ j, ((divided M v ρ a j : ℝ) : ℂ) * z j = ((divided M v ρ a j : ℝ) : ℂ) * z a :=
        fun j => by rw [hconst j]
      rw [Finset.sum_congr rfl fun j _ => t j, ← Finset.sum_mul, ← Complex.ofReal_sum, hrow a,
        Complex.ofReal_one, one_mul]
    rw [hPz] at hsum
    have h1 : lam / ρ = 1 := by
      have := mul_right_cancel₀ hza (hsum.trans (one_mul (z a)).symm)
      exact this
    exact ⟨(div_eq_one_iff_eq hρC).1 h1, z a, hu'⟩
  · right
    have hDpos : 0 < ‖z a - z b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hD0)
    have h1 : ‖lam / ρ‖ ≤ 1 - (Fintype.card ι : ℝ) * δ := le_of_mul_le_mul_right step hDpos
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ0.le, div_le_iff₀ hρ0] at h1
    exact h1

omit [DecidableEq ι] in
/-- **For a positive matrix the gap is strict**: with `v` a positive eigenvector at `ρ`, the least
entry `δ` of the divided matrix is positive, `1 - n δ < 1`, and every complex eigenvalue other than
`ρ` has `‖λ‖ ≤ (1 - n δ) ρ`. (`ρ > 0` follows from the premises, `root_pos_of_pos`.) -/
theorem positive_gap [Nonempty ι] {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 < M i j) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) {ρ : ℝ} (hρ : M *ᵥ v = ρ • v) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ i j, δ ≤ divided M v ρ i j) ∧ 1 - (Fintype.card ι : ℝ) * δ < 1 ∧
      ∀ (lam : ℂ) (u : ι → ℂ), u ≠ 0 → M.map ((↑) : ℝ → ℂ) *ᵥ u = lam • u →
        (lam = ρ ∧ ∃ c : ℂ, u = c • fun i => (v i : ℂ)) ∨
          ‖lam‖ ≤ (1 - (Fintype.card ι : ℝ) * δ) * ρ := by
  have hρ0 := root_pos_of_pos hM hv hρ
  obtain ⟨δ, hδ0, hδ, -⟩ := exists_least_entry hM hv hρ0
  exact ⟨δ, hδ0, hδ, gap_factor_lt_one hδ0, fun _ _ hu h => eigen_gap hv hρ0 hρ hδ hu h⟩

omit [DecidableEq ι] in
/-- **Every eigenvector at the root is a multiple of `v`**, where some `δ > 0` bounds every entry of
the divided matrix (geometric simplicity). -/
theorem root_eigenvectors {M : Matrix ι ι ℝ} {v : ι → ℝ} (hv : ∀ i, 0 < v i) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : M *ᵥ v = ρ • v) {δ : ℝ} (hδ0 : 0 < δ) (hδ : ∀ i j, δ ≤ divided M v ρ i j)
    {u : ι → ℂ} (hu : u ≠ 0) (h : M.map ((↑) : ℝ → ℂ) *ᵥ u = (ρ : ℂ) • u) :
    ∃ c : ℂ, u = c • fun i => (v i : ℂ) := by
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 hu
  haveI : Nonempty ι := ⟨i₀⟩
  rcases eigen_gap hv hρ0 hρ hδ hu h with ⟨-, hc⟩ | hle
  · exact hc
  · rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le] at hle
    have := mul_pos (Nat.cast_pos.2 (Fintype.card_pos (α := ι))) hδ0
    nlinarith

omit [DecidableEq ι] in
/-- **No Jordan chain at the root**: where `Mᵀ w = ρ w` with `w` positive and `v` is positive,
`M u - ρ u = v` has no real solution (the left eigenvector annihilates the left side and not `v`). -/
theorem no_chain [Nonempty ι] {M : Matrix ι ι ℝ} {v w : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hwM : Mᵀ *ᵥ w = ρ • w) :
    ¬ ∃ u : ι → ℝ, M *ᵥ u - ρ • u = v := by
  rintro ⟨u, hu⟩
  have h0 : w ⬝ᵥ (M *ᵥ u - ρ • u) = 0 := by
    rw [dotProduct_sub, dotProduct_mulVec, ← Matrix.mulVec_transpose, hwM, smul_dotProduct,
      dotProduct_smul, sub_self]
  rw [hu] at h0
  exact (dot_pos hv hw).ne' h0

omit [DecidableEq ι] in
/-- A real eigenvector read on complex profiles. -/
theorem mulVec_ofReal_eigen {M : Matrix ι ι ℝ} {v : ι → ℝ} {ρ : ℝ} (hρ : M *ᵥ v = ρ • v) :
    M.map ((↑) : ℝ → ℂ) *ᵥ (fun i => (v i : ℂ)) = (ρ : ℂ) • fun i => (v i : ℂ) := by
  funext i
  have h := congrFun hρ i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  exact_mod_cast h

omit [DecidableEq ι] in
/-- **No complex Jordan chain at the root**: where `Mᵀ w = ρ w` with `w` positive and `v` positive,
`M u - ρ u = v` has no complex solution either (the same left eigenvector, read in `ℂ`). -/
theorem no_chain_complex [Nonempty ι] {M : Matrix ι ι ℝ} {v w : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hwM : Mᵀ *ᵥ w = ρ • w) :
    ¬ ∃ u : ι → ℂ, M.map ((↑) : ℝ → ℂ) *ᵥ u - (ρ : ℂ) • u = fun i => (v i : ℂ) := by
  rintro ⟨u, hu⟩
  have hwC : (M.map ((↑) : ℝ → ℂ))ᵀ *ᵥ (fun i => (w i : ℂ)) = (ρ : ℂ) • fun i => (w i : ℂ) := by
    rw [← Matrix.transpose_map]
    exact mulVec_ofReal_eigen hwM
  have h0 : (fun i => (w i : ℂ)) ⬝ᵥ (M.map ((↑) : ℝ → ℂ) *ᵥ u - (ρ : ℂ) • u) = 0 := by
    rw [dotProduct_sub, dotProduct_mulVec, ← Matrix.mulVec_transpose, hwC, smul_dotProduct,
      dotProduct_smul, sub_self]
  rw [hu] at h0
  have e : (fun i => (w i : ℂ)) ⬝ᵥ (fun i => (v i : ℂ)) = ((w ⬝ᵥ v : ℝ) : ℂ) := by
    simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [e] at h0
  exact (dot_pos hv hw).ne' (Complex.ofReal_eq_zero.1 h0)

/-- `(M - ρ) x = M x - ρ x`, read on complex profiles. -/
theorem sub_root_mulVec (M : Matrix ι ι ℝ) (ρ : ℝ) (x : ι → ℂ) :
    (M.map ((↑) : ℝ → ℂ) - (ρ : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ x =
      M.map ((↑) : ℝ → ℂ) *ᵥ x - (ρ : ℂ) • x := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- **The generalized eigenspace of index two at the root is the line through `v`.** Where `M v = ρ v` with `v`
positive and `ρ > 0`, some `δ > 0` bounds every entry of the divided matrix, and `Mᵀ w = ρ w` with
`w` positive: every complex `u` with `(M - ρ) ^ 2 u = 0` is a multiple of `v`. The vector
`(M - ρ) u` is an eigenvector at `ρ` or zero; if nonzero it is `c v` (`root_eigenvectors`), and
then `c⁻¹ u` would solve `M y - ρ y = v` (`no_chain_complex`). -/
theorem root_generalized {M : Matrix ι ι ℝ} {v w : ι → ℝ} (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : M *ᵥ v = ρ • v) (hwM : Mᵀ *ᵥ w = ρ • w) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : ∀ i j, δ ≤ divided M v ρ i j) (u : ι → ℂ)
    (h2 : (M.map ((↑) : ℝ → ℂ) - (ρ : ℂ) • (1 : Matrix ι ι ℂ)) ^ 2 *ᵥ u = 0) :
    ∃ c : ℂ, u = c • fun i => (v i : ℂ) := by
  obtain ⟨y, hy⟩ : ∃ y, y = M.map ((↑) : ℝ → ℂ) *ᵥ u - (ρ : ℂ) • u := ⟨_, rfl⟩
  have hAy : M.map ((↑) : ℝ → ℂ) *ᵥ y - (ρ : ℂ) • y = 0 := by
    rw [hy, ← sub_root_mulVec, ← sub_root_mulVec, Matrix.mulVec_mulVec, ← pow_two]
    exact h2
  by_cases hy0 : y = 0
  · by_cases hu0 : u = 0
    · exact ⟨0, by rw [hu0, zero_smul]⟩
    · exact root_eigenvectors hv hρ0 hρ hδ0 hδ hu0 (sub_eq_zero.1 (hy ▸ hy0))
  · exfalso
    obtain ⟨i₀, -⟩ := Function.ne_iff.1 hy0
    haveI : Nonempty ι := ⟨i₀⟩
    obtain ⟨c, hc⟩ := root_eigenvectors hv hρ0 hρ hδ0 hδ hy0 (sub_eq_zero.1 hAy)
    have hc0 : c ≠ 0 := fun h0 => hy0 (by rw [hc, h0, zero_smul])
    refine no_chain_complex hv hw hwM ⟨c⁻¹ • u, ?_⟩
    rw [Matrix.mulVec_smul, ← smul_comm, ← smul_sub, ← hy, hc, smul_smul, inv_mul_cancel₀ hc0,
      one_smul]

/-- **The generalized eigenspace at the root is the line through `v`**, at every index. Under the
premises of `root_generalized`: every complex `u` with `(M - ρ) ^ k u = 0` for some `k` is a
multiple of `v`. If `(M - ρ) ^ (j + 2) u = 0`, then `(M - ρ) ^ j u` lies in the index-two space, so
it is `c v` (`root_generalized`), which `M - ρ` sends to zero; so `(M - ρ) ^ (j + 1) u = 0`. -/
theorem root_generalized_pow {M : Matrix ι ι ℝ} {v w : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : M *ᵥ v = ρ • v) (hwM : Mᵀ *ᵥ w = ρ • w)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : ∀ i j, δ ≤ divided M v ρ i j) :
    ∀ (k : ℕ) (u : ι → ℂ),
      (M.map ((↑) : ℝ → ℂ) - (ρ : ℂ) • (1 : Matrix ι ι ℂ)) ^ k *ᵥ u = 0 →
        ∃ c : ℂ, u = c • fun i => (v i : ℂ) := by
  have hAv : (M.map ((↑) : ℝ → ℂ) - (ρ : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ (fun i => (v i : ℂ)) = 0 := by
    rw [sub_root_mulVec, mulVec_ofReal_eigen hρ, sub_self]
  have lower : ∀ (j : ℕ) (u : ι → ℂ),
      (M.map ((↑) : ℝ → ℂ) - (ρ : ℂ) • (1 : Matrix ι ι ℂ)) ^ (j + 2) *ᵥ u = 0 →
        (M.map ((↑) : ℝ → ℂ) - (ρ : ℂ) • (1 : Matrix ι ι ℂ)) ^ (j + 1) *ᵥ u = 0 := by
    intro j u h
    rw [show j + 2 = 2 + j by omega, pow_add, ← Matrix.mulVec_mulVec] at h
    obtain ⟨c, hc⟩ := root_generalized hv hw hρ0 hρ hwM hδ0 hδ _ h
    rw [pow_succ', ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul, hAv, smul_zero]
  intro k
  induction k with
  | zero =>
    intro u h
    rw [pow_zero, Matrix.one_mulVec] at h
    exact ⟨0, by rw [h, zero_smul]⟩
  | succ k ih =>
    intro u h
    cases k with
    | zero =>
      refine root_generalized hv hw hρ0 hρ hwM hδ0 hδ u ?_
      rw [pow_two, ← Matrix.mulVec_mulVec]
      rw [zero_add, pow_one] at h
      rw [h, Matrix.mulVec_zero]
    | succ j => exact ih u (lower j u h)

/-- **Simplicity of the Perron root of a positive matrix**: every complex eigenvector at `ρ` is a
multiple of `v`; `M u - ρ u = v` has no real and no complex solution; and every complex `u` with
`(M - ρ) ^ k u = 0`, for any `k`, is a multiple of `v`. (`ρ > 0` follows from the premises.) -/
theorem positive_simple [Nonempty ι] {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 < M i j) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) {ρ : ℝ} (hρ : M *ᵥ v = ρ • v) :
    (∀ u : ι → ℂ, u ≠ 0 → M.map ((↑) : ℝ → ℂ) *ᵥ u = (ρ : ℂ) • u →
      ∃ c : ℂ, u = c • fun i => (v i : ℂ)) ∧
    (¬ ∃ u : ι → ℝ, M *ᵥ u - ρ • u = v) ∧
    (¬ ∃ u : ι → ℂ, M.map ((↑) : ℝ → ℂ) *ᵥ u - (ρ : ℂ) • u = fun i => (v i : ℂ)) ∧
    ∀ (k : ℕ) (u : ι → ℂ), (M.map ((↑) : ℝ → ℂ) - (ρ : ℂ) • (1 : Matrix ι ι ℂ)) ^ k *ᵥ u = 0 →
      ∃ c : ℂ, u = c • fun i => (v i : ℂ) := by
  have hρ0 := root_pos_of_pos hM hv hρ
  obtain ⟨δ, hδ0, hδ, -⟩ := exists_least_entry hM hv hρ0
  obtain ⟨w, hw, hwM⟩ := exists_left_eigen hM hv hρ
  exact ⟨fun _ hu h => root_eigenvectors hv hρ0 hρ hδ0 hδ hu h, no_chain hv hw hwM,
    no_chain_complex hv hw hwM, root_generalized_pow hv hw hρ0 hρ hwM hδ0 hδ⟩

/-! ## Primitive matrices -/

/-- **The gap of a power.** Where `M v = ρ v` with `v` positive and `ρ > 0`, and every entry of the
divided matrix of `M ^ k` at `ρ ^ k` is at least `δ`: every complex eigenvalue `λ ≠ ρ` of `M` with a
nonzero eigenvector has `‖λ‖ ^ k ≤ (1 - n δ) ρ ^ k`. Through `eigen_gap` at `M ^ k`; no sign of `M`
and no positivity of `M ^ k` is asked. -/
theorem primitive_gap {M : Matrix ι ι ℝ} {k : ℕ} {v : ι → ℝ} (hv : ∀ i, 0 < v i) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : M *ᵥ v = ρ • v) {δ : ℝ}
    (hδ : ∀ i j, δ ≤ divided (M ^ k) v (ρ ^ k) i j) {lam : ℂ} {u : ι → ℂ} (hu : u ≠ 0)
    (h : M.map ((↑) : ℝ → ℂ) *ᵥ u = lam • u) (hne : lam ≠ ρ) :
    ‖lam‖ ^ k ≤ (1 - (Fintype.card ι : ℝ) * δ) * ρ ^ k := by
  have hρk : 0 < ρ ^ k := pow_pos hρ0 k
  have hB : M ^ k *ᵥ v = ρ ^ k • v := pow_mulVec_eigen hρ k
  have hBu : (M ^ k).map ((↑) : ℝ → ℂ) *ᵥ u = lam ^ k • u := by
    have hpow : (M ^ k).map ((↑) : ℝ → ℂ) = M.map ((↑) : ℝ → ℂ) ^ k :=
      Matrix.map_pow M Complex.ofRealHom k
    rw [hpow]
    exact complex_pow_mulVec_eigen h k
  rcases eigen_gap hv hρk hB hδ hu hBu with ⟨-, c, huc⟩ | hle
  · exfalso
    have hMu : M.map ((↑) : ℝ → ℂ) *ᵥ u = (ρ : ℂ) • u := by
      rw [huc, Matrix.mulVec_smul, mulVec_ofReal_eigen hρ, smul_comm]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    have e := congrFun (h.symm.trans hMu) i
    simp only [Pi.smul_apply, smul_eq_mul] at e
    exact hne (mul_right_cancel₀ hi e)
  · rwa [norm_pow] at hle

/-- **Primitive matrices: every other eigenvalue is strictly smaller, with a computable gap.**
Where `M v = ρ v` with `v` positive and `ρ > 0`, and `M ^ k` has positive entries: the least entry
`δ` of the divided matrix of `M ^ k` at `ρ ^ k` is positive (it is `(M ^ k) a b * v b / (ρ ^ k * v a)`
for some `a`, `b`; `divided_entry_ge` gives a lower bound on it a reader can compute), and every complex
eigenvalue `λ ≠ ρ` with a nonzero eigenvector has `‖λ‖ ^ k ≤ (1 - n δ) ρ ^ k`, so `‖λ‖ < ρ`.
Through `primitive_gap`. -/
theorem primitive_strict {M : Matrix ι ι ℝ} {k : ℕ}
    (hpos : ∀ i j, 0 < (M ^ k) i j) {v : ι → ℝ} (hv : ∀ i, 0 < v i) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : M *ᵥ v = ρ • v) {lam : ℂ} {u : ι → ℂ} (hu : u ≠ 0)
    (h : M.map ((↑) : ℝ → ℂ) *ᵥ u = lam • u) (hne : lam ≠ ρ) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ i j, δ ≤ divided (M ^ k) v (ρ ^ k) i j) ∧
      (∃ a b, δ = divided (M ^ k) v (ρ ^ k) a b) ∧
      ‖lam‖ ^ k ≤ (1 - (Fintype.card ι : ℝ) * δ) * ρ ^ k ∧ ‖lam‖ < ρ := by
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 hu
  haveI : Nonempty ι := ⟨i₀⟩
  obtain ⟨δ, hδ0, hδ, hab⟩ := exists_least_entry hpos hv (pow_pos hρ0 k)
  have hle := primitive_gap hv hρ0 hρ hδ hu h hne
  refine ⟨δ, hδ0, hδ, hab, hle, ?_⟩
  by_contra hge
  have h1 : ρ ^ k ≤ ‖lam‖ ^ k := pow_le_pow_left₀ hρ0.le (not_lt.1 hge) k
  have h2 := gap_factor_lt_one (ι := ι) hδ0
  have hρk : 0 < ρ ^ k := pow_pos hρ0 k
  nlinarith

/-- **Dominance of the rate of a primitive web**: for nonnegative `M` with `M ^ k` positive for some
`k > 0`, every complex eigenvalue other than the rate `rate (step M)` is strictly smaller in modulus
(through `primitive_rate_is_root` and `primitive_strict`). -/
theorem primitive_dominance [Nonempty ι] {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) {k : ℕ}
    (hk : 0 < k) (hpos : ∀ i j, 0 < (M ^ k) i j) {lam : ℂ} {u : ι → ℂ} (hu : u ≠ 0)
    (h : M.map ((↑) : ℝ → ℂ) *ᵥ u = lam • u) (hne : lam ≠ rate (step M)) :
    ‖lam‖ < rate (step M) := by
  obtain ⟨hr, v, hv, hMv⟩ := primitive_rate_is_root hM hk hpos
  obtain ⟨-, -, -, -, -, hlt⟩ := primitive_strict hpos hv hr hMv hu h hne
  exact hlt

/-! ## Walls -/

/-- **The identity keeps its start.** The `2 × 2` identity is nonnegative and has the ones as a
positive eigenvector at `1`, which is its rate. It also has an eigenvector `(1, 0)` at `1` that is
not a multiple of the ones, every power with a zero entry, and the ratios of `(1, 0)` read at the
ones never come together: they are `1` and `0` at every step. What it lacks is a `δ > 0` bounding
its divided matrix at the ones: it breaks exactly the premise `δ > 0` of `settling_tendsto` and of
`root_eigenvectors`. -/
theorem identity_wall :
    (∀ i j, 0 ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (fun _ => 1) = (1 : ℝ) • (fun _ => 1) ∧
      rate (step (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 ∧
      (¬ ∃ δ : ℝ, 0 < δ ∧ ∀ i j, δ ≤ divided (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ => 1) 1 i j) ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0] = (1 : ℝ) • ![1, 0] ∧
      (¬ ∃ c : ℝ, (![1, 0] : Fin 2 → ℝ) = c • fun _ => 1) ∧
      (∀ k : ℕ, ((1 : Matrix (Fin 2) (Fin 2) ℝ) ^ k) 0 1 = 0) ∧
      ¬ ∃ c : ℝ, ∀ i : Fin 2, Tendsto (fun t : ℕ =>
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ^ t *ᵥ ![1, 0]) i / ((1 : ℝ) ^ t * 1)) atTop (𝓝 c) := by
  have hnn : ∀ i j, 0 ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := fun i j => by
    rw [Matrix.one_apply]
    split_ifs <;> norm_num
  have hones : (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (fun _ => 1) = (1 : ℝ) • (fun _ => 1) := by simp
  refine ⟨hnn, hones, rate_eq_of_eigen hnn (fun _ => one_pos) hones, ?_, by simp, ?_,
    fun k => by simp, ?_⟩
  · rintro ⟨δ, hδ0, hδ⟩
    have h := hδ 0 1
    rw [divided_apply] at h
    simp at h
    linarith
  · rintro ⟨c, hc⟩
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp at h0 h1
    linarith
  · rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    simp at h0 h1
    linarith

/-- The `2 × 2` swap. -/
def swap2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem swap2_mul_self : swap2 * swap2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swap2, Matrix.mul_apply, Fin.sum_univ_two]

theorem swap2_pow : ∀ k : ℕ, swap2 ^ k = 1 ∨ swap2 ^ k = swap2
  | 0 => Or.inl (pow_zero _)
  | k + 1 => by
    rcases swap2_pow k with h | h
    · right; rw [pow_succ, h, one_mul]
    · left; rw [pow_succ, h, swap2_mul_self]

/-- **The swap has an eigenvalue as large as its rate.** The `2 × 2` swap is nonnegative and has the
ones as a positive eigenvector at `1`, which is its rate; it carries `(1, -1)` to `-1` times itself,
`‖-1‖ = 1` is the rate and `-1 ≠ 1`. Every power of it has a zero entry, so no power is positive: it
breaks exactly the premise `M ^ k > 0` of `primitive_dominance` (and of `primitive_strict`). -/
theorem swap_wall :
    (∀ i j, 0 ≤ swap2 i j) ∧ swap2 *ᵥ (fun _ => 1) = (1 : ℝ) • (fun _ => 1) ∧
      rate (step swap2) = 1 ∧
      swap2.map ((↑) : ℝ → ℂ) *ᵥ ![1, -1] = (-1 : ℂ) • ![1, -1] ∧
      ‖(-1 : ℂ)‖ = rate (step swap2) ∧ (-1 : ℂ) ≠ 1 ∧
      ∀ k : ℕ, ¬ ∀ i j, 0 < (swap2 ^ k) i j := by
  have hnn : ∀ i j, 0 ≤ swap2 i j := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [swap2]
  have hones : swap2 *ᵥ (fun _ => 1) = (1 : ℝ) • (fun _ => 1) := by
    ext i; fin_cases i <;> simp [swap2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hr : rate (step swap2) = 1 := rate_eq_of_eigen hnn (fun _ => one_pos) hones
  refine ⟨hnn, hones, hr, ?_, by rw [hr, norm_neg, norm_one], by norm_num, fun k hk => ?_⟩
  · ext i
    fin_cases i <;> simp [swap2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rcases swap2_pow k with h | h
    · have := hk 0 1
      rw [h] at this
      simp at this
    · have := hk 0 0
      rw [h] at this
      simp [swap2] at this

/-! ## The forward form: total variation, through `ObservationalFidelity` -/

omit [DecidableEq ι] in
/-- The rows of a nonnegative matrix whose rows sum to one, as a finite Markov kernel. -/
noncomputable def rowKernel (P : Matrix ι ι ℝ) (hP : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j = 1) : ObservationalFidelity.FinKernel ι ι :=
  fun i => ⟨P i, hP i, hrow i⟩

/-- **Total variation is one minus the overlap**: `tvDist μ ν = 1 - ∑ y, min (μ y) (ν y)`. Its
one-point form is the stock `ObservationalFidelity.tvDist_le_one_sub_min`, whose proof this
follows. -/
theorem tvDist_eq_one_sub_overlap {Y : Type*} [Fintype Y] (μ ν : ObservationalFidelity.FinDist Y) :
    ObservationalFidelity.tvDist μ ν = 1 - ∑ y, min (μ.w y) (ν.w y) := by
  unfold ObservationalFidelity.tvDist FiniteProb.tvDist
  have habs : ∀ y, |μ.w y - ν.w y| = μ.w y + ν.w y - 2 * min (μ.w y) (ν.w y) := fun y => by
    rcases le_total (μ.w y) (ν.w y) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  rw [Finset.sum_congr rfl fun y _ => habs y, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    μ.sum_eq_one, ν.sum_eq_one, ← Finset.mul_sum]
  ring

/-- **Doeblin's bound on rows**: where every weight of a finite kernel is at least `δ`, any two rows
are within total variation `1 - n δ`, `n` the size of the target (the overlap is at least `n δ`,
`tvDist_eq_one_sub_overlap`). -/
theorem doeblin_tv {X Y : Type*} [Fintype Y] (K : ObservationalFidelity.FinKernel X Y) {δ : ℝ}
    (hδ : ∀ x y, δ ≤ (K x).w y) (x x' : X) :
    ObservationalFidelity.tvDist (K x) (K x') ≤ 1 - (Fintype.card Y : ℝ) * δ := by
  rw [tvDist_eq_one_sub_overlap]
  have h : (Fintype.card Y : ℝ) * δ ≤ ∑ y, min ((K x).w y) ((K x').w y) :=
    calc (Fintype.card Y : ℝ) * δ = ∑ _y : Y, δ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ y, min ((K x).w y) ((K x').w y) :=
          Finset.sum_le_sum fun y _ => le_min (hδ x y) (hδ x' y)
  linarith

omit [DecidableEq ι] in
/-- **Pushing forward contracts by the same factor**: for a stochastic matrix with entries at least
`δ`, two distributions pushed one step forward are within `1 - n δ` times their total-variation
distance (`doeblin_tv`, through `ObservationalFidelity.tvDist_pushKernel_dobrushin`). -/
theorem doeblin_push_contracts {P : Matrix ι ι ℝ} (hP : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j = 1) {δ : ℝ} (hδ : ∀ i j, δ ≤ P i j)
    (μ ν : ObservationalFidelity.FinDist ι) :
    ObservationalFidelity.tvDist (ObservationalFidelity.pushKernel (rowKernel P hP hrow) μ)
        (ObservationalFidelity.pushKernel (rowKernel P hP hrow) ν) ≤
      (1 - (Fintype.card ι : ℝ) * δ) * ObservationalFidelity.tvDist μ ν :=
  ObservationalFidelity.tvDist_pushKernel_dobrushin _ (doeblin_tv _ hδ) μ ν

end Becoming.Representation.PerronGap
