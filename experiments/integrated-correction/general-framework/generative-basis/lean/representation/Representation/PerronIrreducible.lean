import Representation.PerronPrimitive
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Peripheral eigenvalues from closed walks

For a finite nonempty irreducible nonnegative real matrix, adding the identity gives a
positive power. Subtracting the identity transports the primitive Perron results back
to the original matrix. Along every positive entry, a peripheral eigenvector's phase
advances by the same unit complex number. The allowable advances are characterized by
the lengths of the closed walks at any one vertex.

The gcd of the return lengths is a positive period independent of the vertex. The
peripheral eigenvalues are the rate times the roots of unity of that order, so their
number is the period. Period one is equivalent to primitivity under irreducibility. An
irreducible matrix has an entrywise positive power at a positive exponent exactly when
its rate is its only peripheral eigenvalue.
There is a surjective labelling of the vertices by residues modulo the period, and every
positive entry advances the label by one.

We also prove that the Perron root of an irreducible nonnegative matrix is a simple root of
its characteristic polynomial (`perron_charpoly_simple_root`), contrasted with the reducible
`2 × 2` identity wall (`perron_reducible_double_root_wall`). Outside this module remain block
form after a permutation, the general reducible case, and Gelfand's formula for a matrix
without a positive eigenvector.
-/

namespace Becoming.Representation.PerronIrreducible

open Matrix Perron PerronGap PerronPrimitive
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- At equality in the finite triangle inequality with nonnegative real weights,
each positively weighted term has the same direction as the sum, in cross-multiplied form. -/
theorem weighted_sum_phase (a : ι → ℝ) (z : ι → ℂ) (ha : ∀ j, 0 ≤ a j)
    {s : ℂ} (hs : s = ∑ j, a j • z j) (he : ‖s‖ = ∑ j, a j * ‖z j‖)
    (j : ι) (hj : 0 < a j) :
    (‖s‖ : ℂ) * z j = (‖z j‖ : ℂ) * s := by
  classical
  let x (i : ι) := a i • z i
  let t := ∑ i ∈ Finset.univ.erase j, x i
  have hx (i : ι) : ‖x i‖ = a i * ‖z i‖ := by
    simp [x, Real.norm_eq_abs, abs_of_nonneg (ha i)]
  have hsplit : x j + t = s := by
    rw [hs]
    exact Finset.add_sum_erase _ _ (Finset.mem_univ j)
  have ht : ‖t‖ ≤ ∑ i ∈ Finset.univ.erase j, ‖x i‖ := norm_sum_le _ _
  have hfull : ‖x j‖ + ∑ i ∈ Finset.univ.erase j, ‖x i‖ = ‖s‖ := by
    rw [Finset.add_sum_erase _ (fun i => ‖x i‖) (Finset.mem_univ j), he]
    simp_rw [hx]
  have hadd : ‖x j + t‖ = ‖x j‖ + ‖t‖ :=
    le_antisymm (norm_add_le _ _) (hsplit ▸ hfull ▸ by linarith)
  have hr := sameRay_iff_norm_smul_eq.mp (sameRay_iff_norm_add.mpr hadd)
  simp only [Complex.real_smul] at hr
  have hscaled : (‖s‖ : ℂ) * x j = (‖x j‖ : ℂ) * s := by
    rw [← hsplit, hadd, Complex.ofReal_add, add_mul, mul_add, hr]
  rw [hx, Complex.ofReal_mul, show x j = (a j : ℂ) * z j from rfl] at hscaled
  apply mul_left_cancel₀ (show (a j : ℂ) ≠ 0 by exact_mod_cast hj.ne')
  linear_combination hscaled

variable [DecidableEq ι] {M : Matrix ι ι ℝ}

/-- A finite real matrix is irreducible iff it is nonnegative and each ordered pair has a positive entry in some power of positive exponent. -/
theorem irreducible_iff_walks : M.IsIrreducible ↔
    (∀ i j, 0 ≤ M i j) ∧ ∀ i j, ∃ k > 0, 0 < (M ^ k) i j :=
  ⟨fun h => ⟨h.nonneg, (Matrix.isIrreducible_iff_exists_pow_pos h.nonneg).mp h⟩,
   fun ⟨hn, h⟩ => (Matrix.isIrreducible_iff_exists_pow_pos hn).mpr h⟩

/-- This restates Mathlib’s `Matrix.isPrimitive_iff` for real matrices. Primitivity means nonnegative entries and an entrywise positive power at a positive exponent. -/
theorem primitive_iff_positive_power : M.IsPrimitive ↔
    (∀ i j, 0 ≤ M i j) ∧ ∃ k > 0, ∀ i j, 0 < (M ^ k) i j :=
  Matrix.isPrimitive_iff M

omit [Fintype ι] in
/-- Adding the identity to an entrywise nonnegative matrix preserves entrywise nonnegativity. -/
theorem shift_nonneg (hn : ∀ i j, 0 ≤ M i j) (i j : ι) : 0 ≤ (1 + M) i j := by
  simp only [Matrix.add_apply, Matrix.one_apply]
  split_ifs <;> linarith [hn i j]

/-- If `M` is nonnegative and `r ≤ a`, then `M ^ r ≤ (1 + M) ^ a` entrywise. -/
theorem pow_le_shift_pow (hn : ∀ i j, 0 ≤ M i j) (a r : ℕ) (hr : r ≤ a) (i j : ι) :
    (M ^ r) i j ≤ ((1 + M) ^ a) i j := by
  induction a generalizing r i j with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hr; simp
  | succ a ih =>
    rw [pow_succ (1 + M), mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply]
    have hp := pow_entry_nonneg (shift_nonneg hn) a
    cases r with
    | zero =>
      exact (ih 0 (Nat.zero_le _) i j).trans (le_add_of_nonneg_right
        (Finset.sum_nonneg fun l _ => mul_nonneg (hp i l) (hn l j)))
    | succ r =>
      rw [pow_succ, Matrix.mul_apply]
      exact (Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_right (ih r (by omega) i l) (hn l j)).trans
          (le_add_of_nonneg_left (hp i j))

variable [Nonempty ι]

/-- For a finite nonempty irreducible matrix `M`, some power of `1 + M` at a positive exponent is entrywise positive. -/
theorem shift_positive_power (h : M.IsIrreducible) :
    ∃ N > 0, ∀ i j, 0 < ((1 + M) ^ N) i j := by
  choose k hk hp using (irreducible_iff_walks.mp h).2
  obtain ⟨p, hmax⟩ := Finite.exists_max (fun p : ι × ι => k p.1 p.2)
  exact ⟨k p.1 p.2, hk _ _, fun i j =>
    (hp i j).trans_le (pow_le_shift_pow h.nonneg _ _ (hmax (i,j)) i j)⟩

omit [Nonempty ι] in
/-- For any real profile `v` and scalar `r`, `(I + M)v = (1 + r)v` iff `Mv = rv`. -/
theorem shift_eigen_iff {v : ι → ℝ} {r : ℝ} :
    (1 + M) *ᵥ v = (1 + r) • v ↔ M *ᵥ v = r • v := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, add_smul, one_smul, add_right_inj]

omit [Nonempty ι] in
/-- A positive-length return gives a positive incoming edge, even on a singleton. -/
theorem positive_incoming (h : M.IsIrreducible) (i : ι) : ∃ j, 0 < M j i := by
  obtain ⟨k, hk, hp⟩ := (irreducible_iff_walks.mp h).2 i i
  cases k with
  | zero => omega
  | succ k =>
    rw [pow_succ, Matrix.mul_apply] at hp
    obtain ⟨j, -, hj⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun j _ => mul_nonneg (pow_entry_nonneg h.nonneg k i j) (h.nonneg j i))).mp hp
    exact ⟨j, pos_of_mul_pos_right hj (pow_entry_nonneg h.nonneg k i j)⟩

/-- A finite nonempty irreducible real matrix has positive rate and a positive right eigenvector at that rate. -/
theorem irreducible_perron (h : M.IsIrreducible) : 0 < rate (step M) ∧
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ M *ᵥ v = rate (step M) • v := by
  obtain ⟨k, hk, hp⟩ := shift_positive_power h
  obtain ⟨s, -, v, hv, he⟩ := exists_pos_eigen_of_primitive (shift_nonneg h.nonneg) hk hp
  have he' : M *ᵥ v = (s - 1) • v := shift_eigen_iff.mp (by simpa using he)
  rw [rate_eq_of_eigen h.nonneg hv he']
  refine ⟨?_, v, hv, he'⟩
  let i : ι := Classical.choice ‹Nonempty ι›
  obtain ⟨j, hj⟩ := positive_incoming h i
  have hpos : 0 < (M *ᵥ v) j := (Finset.sum_pos_iff_of_nonneg
    (fun l _ => mul_nonneg (h.nonneg j l) (hv l).le)).mpr ⟨i, Finset.mem_univ _, mul_pos hj (hv i)⟩
  rw [he', Pi.smul_apply, smul_eq_mul] at hpos
  exact pos_of_mul_pos_left hpos (hv j).le

local notation "ρ" => rate (step M)

/-- For finite nonempty irreducible `M` with positive right eigenvector `v` at its rate, every nonnegative nonzero real eigenvector has that eigenvalue and is a positive multiple of `v`. -/
theorem irreducible_unique (h : M.IsIrreducible) {v w : ι → ℝ}
    (hv : ∀ i, 0 < v i) (he : M *ᵥ v = ρ • v)
    (hw : ∀ i, 0 ≤ w i) (hw0 : w ≠ 0) {s : ℝ} (hs : M *ᵥ w = s • w) :
    s = ρ ∧ ∃ c : ℝ, 0 < c ∧ w = c • v := by
  obtain ⟨k, -, hp⟩ := shift_positive_power h
  obtain ⟨hr, hc⟩ := pos_eigen_unique_of_primitive (shift_nonneg h.nonneg) hp hv hw hw0
    (shift_eigen_iff.mpr he) (shift_eigen_iff.mpr hs)
  exact ⟨by linarith, hc⟩

/-- For finite nonempty irreducible `M`, a positive right eigenvector at its rate gives a positive left eigenvector at the same rate. -/
theorem irreducible_left (h : M.IsIrreducible) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (he : M *ᵥ v = ρ • v) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ Mᵀ *ᵥ w = ρ • w := by
  obtain ⟨k, hk, hp⟩ := shift_positive_power h
  obtain ⟨w, hw, hl⟩ := primitive_left_eigen (shift_nonneg h.nonneg) hk hp hv (shift_eigen_iff.mpr he)
  rw [Matrix.transpose_add, Matrix.transpose_one] at hl
  exact ⟨w, hw, shift_eigen_iff.mp hl⟩

local notation "A" => M.map ((↑) : ℝ → ℂ)

/-- For finite nonempty irreducible `M` with positive right eigenvector `v` at its rate `ρ`, every complex vector killed by `(A − ρI)^m` is a complex multiple of `v`. -/
theorem irreducible_generalized (h : M.IsIrreducible) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (he : M *ᵥ v = ρ • v) (m : ℕ) (u : ι → ℂ)
    (hu : (A - (ρ : ℂ) • 1) ^ m *ᵥ u = 0) :
    ∃ c : ℂ, u = c • fun i => (v i : ℂ) := by
  obtain ⟨k, -, hp⟩ := shift_positive_power h
  apply primitive_generalized hp hv (shift_eigen_iff.mpr he) m u
  have eqn : (1 + M).map ((↑) : ℝ → ℂ) - ((1 + ρ : ℝ) : ℂ) • 1 = A - (ρ : ℂ) • 1 := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, Complex.ofReal_add]
    split_ifs <;> push_cast <;> ring
  rwa [eqn]


/-- For a nonzero eigenvector at the rate in modulus, irreducibility forces its
moduli onto the positive Perron ray and determines its phase change on each edge. -/
theorem wielandt_phase (h : M.IsIrreducible) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (he : M *ᵥ v = ρ • v) {lam : ℂ} {u : ι → ℂ} (hu : u ≠ 0)
    (heu : A *ᵥ u = lam • u) (hl : ‖lam‖ = ρ) :
    (∃ c : ℝ, 0 < c ∧ ∀ i, ‖u i‖ = c * v i) ∧
    (∀ i, u i ≠ 0) ∧ ∀ i j, 0 < M i j →
      u j / (‖u j‖ : ℂ) = (lam / (ρ : ℂ)) * (u i / (‖u i‖ : ℂ)) := by
  let a (i : ι) := ‖u i‖
  have row (i : ι) : lam * u i = ∑ j, M i j • u j := (congrFun heu i).symm
  have leRow (i : ι) : ρ * a i ≤ (M *ᵥ a) i := calc
    ρ * a i = ‖lam * u i‖ := by rw [norm_mul, hl]
    _ ≤ ∑ j, ‖M i j • u j‖ := row i ▸ norm_sum_le _ _
    _ = (M *ᵥ a) i := by
      change _ = ∑ j, M i j * ‖u j‖
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h.nonneg _ _)]
  obtain ⟨w, hw, hwM⟩ := irreducible_left h hv he
  have paired : w ⬝ᵥ (ρ • a) = w ⬝ᵥ (M *ᵥ a) := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hwM, smul_dotProduct, dotProduct_smul]
  have ha : M *ᵥ a = ρ • a := by
    funext i
    have eqTerm := (Finset.sum_eq_sum_iff_of_le fun j (_ : j ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (leRow j) (hw j).le).mp paired i (Finset.mem_univ _)
    exact (mul_left_cancel₀ (hw i).ne' eqTerm).symm
  have ha0 : a ≠ 0 := fun h0 => hu (funext fun i => norm_eq_zero.mp (congrFun h0 i))
  obtain ⟨-, c, hc, hcv⟩ := irreducible_unique h hv he (fun i => norm_nonneg _) ha0 ha
  have habs (i : ι) : ‖u i‖ = c * v i := congrFun hcv i
  have hnorm (i : ι) : 0 < ‖u i‖ := habs i ▸ mul_pos hc (hv i)
  refine ⟨⟨c, hc, habs⟩, fun i => norm_pos_iff.mp (hnorm i), fun i j hij => ?_⟩
  have eqNorm : ‖lam * u i‖ = ∑ j, M i j * ‖u j‖ := by
    rw [norm_mul, hl]
    exact (congrFun ha i).symm
  have hedge := weighted_sum_phase _ u (h.nonneg i) (row i) eqNorm j hij
  rw [norm_mul, hl, Complex.ofReal_mul] at hedge
  have hr : (ρ : ℂ) ≠ 0 := by exact_mod_cast (irreducible_perron h).1.ne'
  have hni (l : ι) : (‖u l‖ : ℂ) ≠ 0 := by exact_mod_cast (hnorm l).ne'
  field_simp [hr, hni]
  linear_combination hedge

/-- Every positive return entry at the chosen vertex imposes its length as a root equation. -/
def ClosedAt (M : Matrix ι ι ℝ) (i : ι) (ω : ℂ) : Prop :=
  ∀ l : ℕ, 0 < (M ^ l) i i → ω ^ l = 1

/-- A unit phase at each vertex, advancing by a fixed factor along positive entries. -/
structure EdgePhases (M : Matrix ι ι ℝ) (ω : ℂ) (φ : ι → ℂ) : Prop where
  unit (i : ι) : ‖φ i‖ = 1
  edge (i j : ι) : 0 < M i j → φ j = ω * φ i

omit [Nonempty ι] in
/-- For nonnegative `M`, positive power entries from `i` to `j` at length `a` and from `j` to `l` at length `b` give a positive entry from `i` to `l` at length `a+b`. -/
theorem walk_append (hn : ∀ i j, 0 ≤ M i j) {a b : ℕ} {i j l : ι}
    (ha : 0 < (M ^ a) i j) (hb : 0 < (M ^ b) j l) : 0 < (M ^ (a+b)) i l := by
  rw [pow_add, Matrix.mul_apply]
  exact (Finset.sum_pos_iff_of_nonneg (fun t _ =>
    mul_nonneg (pow_entry_nonneg hn a i t) (pow_entry_nonneg hn b t l))).mpr
      ⟨j, Finset.mem_univ _, mul_pos ha hb⟩

omit [Nonempty ι] in
/-- For nonnegative `M`, if `φ` advances by a factor `ω` on every positive entry, then `φ j = ω^k * φ i` whenever `(M ^ k) i j > 0`. -/
theorem phase_along_walk (hn : ∀ i j, 0 ≤ M i j) {ω : ℂ} {φ : ι → ℂ}
    (hedge : ∀ i j, 0 < M i j → φ j = ω * φ i)
    (k : ℕ) {i j : ι} (hp : 0 < (M ^ k) i j) : φ j = ω ^ k * φ i := by
  induction k generalizing j with
  | zero =>
    by_cases hij : i = j
    · simp [hij]
    · simp [hij] at hp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply] at hp
    obtain ⟨l, -, hl⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun t _ => mul_nonneg (pow_entry_nonneg hn k i t) (hn t j))).mp hp
    rw [hedge l j (pos_of_mul_pos_right hl (pow_entry_nonneg hn k i l)),
      ih (pos_of_mul_pos_left hl (hn l j)), pow_succ]
    ring

omit [Nonempty ι] in
/-- For irreducible `M`, the return equations at one vertex force `‖ω‖ = 1` and give unit vertex phases advancing by `ω` on every positive entry. -/
theorem phases_of_closed (h : M.IsIrreducible) (i₀ : ι) {ω : ℂ} (hc : ClosedAt M i₀ ω) :
    ‖ω‖ = 1 ∧ ∃ φ, EdgePhases M ω φ := by
  have walks := (irreducible_iff_walks.mp h).2
  choose k hk hp using walks i₀
  have hpow := congrArg norm (hc (k i₀) (hp i₀))
  rw [norm_pow, norm_one] at hpow
  have hunit := (pow_eq_one_iff_of_nonneg (norm_nonneg ω) (hk i₀).ne').mp hpow
  have hn : ω ≠ 0 := fun hz => by simp [hz] at hunit
  refine ⟨hunit, fun i => ω ^ k i, ⟨fun i => by simp [norm_pow, hunit], ?_⟩⟩
  intro i j hij
  obtain ⟨m, -, hm⟩ := walks j i₀
  have e : 0 < (M ^ 1) i j := by simpa using hij
  have h1 := hc _ (walk_append h.nonneg (hp j) hm)
  have h2 := hc _ (walk_append h.nonneg (walk_append h.nonneg (hp i) e) hm)
  rw [pow_add] at h1 h2
  rw [mul_comm ω, ← pow_succ]
  exact mul_right_cancel₀ (pow_ne_zero m hn) (h1.trans h2.symm)

omit [Nonempty ι] [DecidableEq ι] in
/-- For nonnegative `M` with unit edge phases `φ` advancing by `ω`, complex matrix multiplication satisfies `A(φz) = ωφ(Az)` coordinatewise. -/
theorem phase_mulVec (hn : ∀ i j, 0 ≤ M i j) {ω : ℂ} {φ : ι → ℂ}
    (p : EdgePhases M ω φ) (z : ι → ℂ) (i : ι) :
    (A *ᵥ (fun j => φ j * z j)) i = ω * φ i * (A *ᵥ z) i := by
  change ∑ j, (M i j : ℂ) * (φ j * z j) = ω * φ i * ∑ j, (M i j : ℂ) * z j
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rcases (hn i j).eq_or_lt with hz | hp
  · simp [← hz]
  · rw [p.edge i j hp]; ring

omit [Nonempty ι] [DecidableEq ι] in
/-- For nonnegative `M` with unit edge phases `φ` advancing by `ω`, `Az = μz` gives `A(φz) = (ωμ)(φz)`, and `φz` has the same nonzero coordinates as `z`. -/
theorem rotate_eigen (hn : ∀ i j, 0 ≤ M i j) {ω μ : ℂ} {φ z : ι → ℂ}
    (p : EdgePhases M ω φ) (he : A *ᵥ z = μ • z) :
    A *ᵥ (fun i => φ i * z i) = (ω * μ) • (fun i => φ i * z i) ∧
      ∀ i, φ i * z i ≠ 0 ↔ z i ≠ 0 := by
  constructor
  · funext i
    rw [phase_mulVec hn p, he]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro i
    have hi : φ i ≠ 0 := fun hz => by simpa [hz] using p.unit i
    simp [hi]

/-- For finite nonempty irreducible `M`, `ω` has norm one and `ρω` is a complex eigenvalue iff `ω^ℓ = 1` for every return length `ℓ` at the chosen vertex. -/
theorem peripheral_iff_closed (h : M.IsIrreducible) (i₀ : ι) (ω : ℂ) :
    (‖ω‖ = 1 ∧ ∃ u : ι → ℂ, u ≠ 0 ∧ A *ᵥ u = ((ρ : ℂ) * ω) • u) ↔ ClosedAt M i₀ ω := by
  obtain ⟨hr, v, hv, he⟩ := irreducible_perron h
  have hr' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  constructor
  · rintro ⟨hw, u, hu, heu⟩
    have hl : ‖(ρ : ℂ) * ω‖ = ρ := by simp [hw, abs_of_pos hr]
    obtain ⟨-, h0, hedge⟩ := wielandt_phase h hv he hu heu hl
    rw [mul_div_cancel_left₀ _ hr'] at hedge
    let φ (i : ι) := u i / (‖u i‖ : ℂ)
    have hφ : φ i₀ ≠ 0 := div_ne_zero (h0 _) (by exact_mod_cast (norm_ne_zero_iff.mpr (h0 i₀)))
    intro l hp
    have eqn := phase_along_walk (φ := φ) h.nonneg hedge l hp
    exact mul_right_cancel₀ hφ (eqn.symm.trans (one_mul _).symm)
  · intro hc
    obtain ⟨hw, φ, p⟩ := phases_of_closed h i₀ hc
    obtain ⟨hev, hnz⟩ := rotate_eigen h.nonneg p (mulVec_ofReal_eigen he)
    refine ⟨hw, _, fun hz => ?_, by simpa [mul_comm ω] using hev⟩
    exact (hnz i₀).mpr (by exact_mod_cast (hv i₀).ne') (congrFun hz i₀)

/-- For finite nonempty irreducible `M`, `λ` is an eigenvalue of modulus `ρ` iff `λ = ρω` with all return equations at one vertex satisfied. `Perron.eigen_abs_le_rate` bounds the modulus of every eigenvalue with a nonzero complex eigenvector by `ρ`, making this the outer circle. -/
theorem peripheral_spectrum (h : M.IsIrreducible) (i₀ : ι) (lam : ℂ) :
    (‖lam‖ = ρ ∧ ∃ u : ι → ℂ, u ≠ 0 ∧ A *ᵥ u = lam • u) ↔
      ∃ ω : ℂ, lam = (ρ : ℂ) * ω ∧ ClosedAt M i₀ ω := by
  have hr := (irreducible_perron h).1
  have hr' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  constructor
  · rintro ⟨hl, hu⟩
    have eqn : lam = (ρ : ℂ) * (lam / ρ) := by field_simp
    refine ⟨_, eqn, (peripheral_iff_closed h i₀ _).mp ⟨?_, eqn ▸ hu⟩⟩
    simp [hl, abs_of_pos hr, hr.ne']
  · rintro ⟨ω, rfl, hc⟩
    obtain ⟨hw, hu⟩ := (peripheral_iff_closed h i₀ _).mpr hc
    exact ⟨by simp [hw, abs_of_pos hr], hu⟩

omit [Nonempty ι] in
/-- This restates the implication from Mathlib’s `pow_gcd_eq_one` for returns. If `ω` satisfies the return equations at `i` and `a,b` are return lengths there, then `ω^(gcd a b) = 1`. -/
theorem two_return_gcd {i : ι} {ω : ℂ} (hc : ClosedAt M i ω) {a b : ℕ}
    (ha : 0 < (M ^ a) i i) (hb : 0 < (M ^ b) i i) : ω ^ Nat.gcd a b = 1 :=
  pow_gcd_eq_one.mpr ⟨hc _ ha, hc _ hb⟩


omit [Nonempty ι] in
/-- For an irreducible matrix and a phase satisfying all return equations at one
vertex, multiplication by that phase preserves the complex eigenvalue set in both directions. -/
theorem rotation_iff (h : M.IsIrreducible) (i₀ : ι) {ω : ℂ} (hc : ClosedAt M i₀ ω) (μ : ℂ) :
    (∃ z : ι → ℂ, z ≠ 0 ∧ A *ᵥ z = μ • z) ↔
      ∃ u : ι → ℂ, u ≠ 0 ∧ A *ᵥ u = (ω * μ) • u := by
  have move {θ ν : ℂ} (hc' : ClosedAt M i₀ θ) :
      (∃ z : ι → ℂ, z ≠ 0 ∧ A *ᵥ z = ν • z) →
      ∃ u : ι → ℂ, u ≠ 0 ∧ A *ᵥ u = (θ * ν) • u := by
    obtain ⟨-, φ, p⟩ := phases_of_closed h i₀ hc'
    rintro ⟨z, hz, he⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    obtain ⟨hu, hs⟩ := rotate_eigen h.nonneg p he
    exact ⟨_, fun h0 => (hs i).mpr hi (congrFun h0 i), hu⟩
  have hinv : ClosedAt M i₀ ω⁻¹ := fun l hl => by rw [inv_pow, hc l hl, inv_one]
  have hω : ω ≠ 0 := fun hz => by simpa [hz] using (phases_of_closed h i₀ hc).1
  exact ⟨move hc, fun hu => by simpa [hω] using move hinv hu⟩

/-- For finite nonempty irreducible `M` with positive Perron vector `v` and unit edge phases `φ` advancing by `ω`, every vector killed by `(A − ρωI)^m` is a complex multiple of `φv`. -/
theorem rotated_generalized (h : M.IsIrreducible) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (he : M *ᵥ v = ρ • v) {ω : ℂ} {φ : ι → ℂ} (p : EdgePhases M ω φ)
    (m : ℕ) (u : ι → ℂ) (hu : (A - ((ρ : ℂ) * ω) • 1) ^ m *ᵥ u = 0) :
    ∃ c : ℂ, u = c • fun i => φ i * (v i : ℂ) := by
  let D := Matrix.diagonal φ
  let B := A - (ρ : ℂ) • 1
  let C := A - ((ρ : ℂ) * ω) • 1
  have inter : SemiconjBy D (ω • B) C := by
    change D * (ω • B) = C * D
    ext i j
    have e : φ i * ω * (M i j : ℂ) = (M i j : ℂ) * φ j := by
      rcases (h.nonneg i j).eq_or_lt with hz | hp
      · simp [← hz]
      · rw [p.edge i j hp]; ring
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, B, C, Matrix.sub_apply,
      Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs with hij
    · subst j; linear_combination e
    · linear_combination e
  have hφ (i : ι) : φ i ≠ 0 := fun hz => by simpa [hz] using p.unit i
  have hω : ω ≠ 0 := by
    let i : ι := Classical.choice ‹Nonempty ι›
    obtain ⟨j, hj⟩ := positive_incoming h i
    intro hz
    exact hφ i (by simpa only [hz, zero_mul] using p.edge j i hj)
  let z := (Matrix.diagonal fun i => (φ i)⁻¹) *ᵥ u
  have hz : D *ᵥ z = u := by
    funext i
    simp [D, z, Matrix.mulVec_diagonal, hφ]
  have e : D * (ω • B) ^ m = C ^ m * D := inter.pow_right m
  have ez := congrArg (fun T : Matrix ι ι ℂ => T *ᵥ z) e
  change (D * (ω • B) ^ m) *ᵥ z = (C ^ m * D) *ᵥ z at ez
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz, show C ^ m *ᵥ u = 0 from hu,
    smul_pow, Matrix.smul_mulVec] at ez
  have killed : B ^ m *ᵥ z = 0 := by
    funext i
    have ei := congrFun ez i
    change (Matrix.diagonal φ *ᵥ (ω ^ m • (B ^ m *ᵥ z))) i = 0 at ei
    simpa [Matrix.mulVec_diagonal, hφ, hω] using ei
  obtain ⟨c, hc⟩ := irreducible_generalized h hv he m z killed
  refine ⟨c, ?_⟩
  rw [← hz, hc]
  funext i
  simp only [D, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  ring

/-- Given an irreducible matrix, a positive Perron vector and the return equations at
one vertex, the entire generalized eigenspace at the rotated rate is the rotated line. -/
theorem peripheral_line (h : M.IsIrreducible) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (he : M *ᵥ v = ρ • v) (i₀ : ι) {ω : ℂ} (hc : ClosedAt M i₀ ω) :
    ∃ φ, EdgePhases M ω φ ∧ ∀ u : ι → ℂ,
      (∃ m : ℕ, (A - ((ρ : ℂ) * ω) • 1) ^ m *ᵥ u = 0) ↔
        ∃ c : ℂ, u = c • fun i => φ i * (v i : ℂ) := by
  obtain ⟨-, φ, p⟩ := phases_of_closed h i₀ hc
  refine ⟨φ, p, fun u => ⟨fun ⟨m, hu⟩ => rotated_generalized h hv he p m u hu, ?_⟩⟩
  rintro ⟨c, rfl⟩
  obtain ⟨hev, -⟩ := rotate_eigen h.nonneg p (mulVec_ofReal_eigen he)
  rw [mul_comm ω] at hev
  refine ⟨1, ?_⟩
  rw [pow_one, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, hev, sub_self, smul_zero]

/-- For a finite nonempty nonnegative matrix with an entrywise positive power at positive exponent,
the return equations at a vertex hold exactly for `ω = 1`. Equivalently, `ω` has norm one and
`ρ * ω` is a complex eigenvalue exactly when `ω = 1`. This corollary supplies no strict bound
with a computable gap. Under the same matrix
premises, for a nonzero complex eigenvector at `lam ≠ ρ`, `PerronGap.primitive_dominance` gives
`‖lam‖ < ρ` through the computable gap of `PerronGap.primitive_strict`. -/
theorem primitive_only_one (h : M.IsPrimitive) (i₀ : ι) {ω : ℂ} :
    (ClosedAt M i₀ ω ↔ ω = 1) ∧
    ((‖ω‖ = 1 ∧ ∃ u : ι → ℂ, u ≠ 0 ∧ A *ᵥ u = ((ρ : ℂ) * ω) • u) ↔ ω = 1) := by
  have hi := h.isIrreducible
  have onlyOne : ClosedAt M i₀ ω ↔ ω = 1 := by
    constructor
    · intro hc
      obtain ⟨k, -, hk⟩ := h.exists_pos_pow
      obtain ⟨j, hj⟩ := positive_incoming hi i₀
      have hk1 := hc (k+1) (walk_append h.nonneg (hk i₀ j) (by simpa using hj : 0 < (M^1) j i₀))
      simpa [pow_succ, hc k (hk i₀ i₀)] using hk1
    · rintro rfl l _
      exact one_pow l
  exact ⟨onlyOne, (peripheral_iff_closed hi i₀ ω).trans onlyOne⟩

/-- The two-kind swap has identity as every even power and the swap itself as every odd power. -/
theorem swap_parity (m : ℕ) :
    swap2 ^ (2*m) = 1 ∧ swap2 ^ (2*m+1) = swap2 := by
  have h2 : swap2 ^ 2 = 1 := by rw [pow_two, swap2_mul_self]
  simp [pow_succ swap2 (2*m), pow_mul, h2]

/-- The irreducible swap lacks the positive power required by `primitive_only_one`, and `−1` both satisfies the return equations at vertex zero and is a peripheral eigenvalue. -/
theorem swap_return_wall :
    swap2.IsIrreducible ∧ (∀ k : ℕ, ¬ ∀ i j, 0 < (swap2 ^ k) i j) ∧ ClosedAt swap2 0 (-1) ∧
    ‖(-1 : ℂ)‖ = rate (step swap2) ∧
    ∃ u : Fin 2 → ℂ, u ≠ 0 ∧ swap2.map ((↑) : ℝ → ℂ) *ᵥ u = (-1 : ℂ) • u := by
  have hi : swap2.IsIrreducible := irreducible_iff_walks.mpr ⟨swap_wall.1, by
    intro i j
    by_cases hij : i = j
    · subst j; exact ⟨2, by decide, by simp [pow_two, swap2_mul_self]⟩
    · refine ⟨1, by decide, ?_⟩
      fin_cases i <;> fin_cases j <;> simp_all [swap2]⟩
  have hc : ClosedAt swap2 0 (-1) := by
    intro l hl
    rcases Nat.even_or_odd' l with ⟨m, rfl | rfl⟩
    · simp [pow_mul]
    · rw [(swap_parity m).2] at hl
      norm_num [swap2] at hl
  have ep := ((peripheral_iff_closed hi 0 _).mpr hc).2
  refine ⟨hi, swap_wall.2.2.2.2.2.2, hc, swap_wall.2.2.2.2.1, ?_⟩
  simpa [swap_wall.2.2.1] using ep

/-- The two-kind identity shows why `irreducible_unique` and `irreducible_generalized` require irreducibility. It fixes the independent nonnegative vectors `(1,1)` and `(1,0)` at its rate one. -/
theorem identity_irreducibility_wall :
    let I : Matrix (Fin 2) (Fin 2) ℝ := 1
    ¬ I.IsIrreducible ∧ (∀ i j, 0 ≤ I i j) ∧ rate (step I) = 1 ∧
    I *ᵥ (fun _ => 1) = (1 : ℝ) • (fun _ => 1) ∧
    I *ᵥ ![1, 0] = (1 : ℝ) • ![1, 0] ∧
    LinearIndependent ℝ (![![1, 0], fun _ => 1] : Fin 2 → Fin 2 → ℝ) := by
  dsimp only
  obtain ⟨hn, he, hr, -, hw, hind, hz, -⟩ := identity_wall
  refine ⟨fun hi => ?_, hn, hr, he, hw, linearIndependent_fin2.mpr ⟨?_, ?_⟩⟩
  · obtain ⟨k, -, hp⟩ := (irreducible_iff_walks.mp hi).2 0 1
    rw [hz k] at hp
    exact lt_irrefl _ hp
  · intro h0
    exact one_ne_zero (congrFun h0 0)
  · exact fun c hc => hind ⟨c, hc.symm⟩

/-- A swap beside a fixed vertex. -/
def swapFixed : Matrix (Fin 3) (Fin 3) ℝ := !![0,1,0; 1,0,0; 0,0,1]

/-- Dropping irreducibility in the forward direction of `peripheral_iff_closed`, the nonnegative swap beside a fixed vertex fixes the ones at rate one and has peripheral eigenvalue `−1`, which fails the fixed vertex’s length-one return equation. -/
theorem fixed_vertex_wall :
    ¬ swapFixed.IsIrreducible ∧ (∀ i j, 0 ≤ swapFixed i j) ∧
    swapFixed *ᵥ (fun _ => 1) = (1 : ℝ) • (fun _ => 1) ∧ rate (step swapFixed) = 1 ∧
    (∃ u : Fin 3 → ℂ, u ≠ 0 ∧ swapFixed.map ((↑) : ℝ → ℂ) *ᵥ u = (-1 : ℂ) • u) ∧
    ‖(-1 : ℂ)‖ = rate (step swapFixed) ∧ 0 < (swapFixed ^ 1) 2 2 ∧ (-1 : ℂ) ^ 1 ≠ 1 := by
  have hn : ∀ i j, 0 ≤ swapFixed i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [swapFixed]
  have he : swapFixed *ᵥ (fun _ => 1) = (1 : ℝ) • (fun _ => 1) := by
    ext i; fin_cases i <;> norm_num [swapFixed, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hr := rate_eq_of_eigen hn (fun _ => one_pos) he
  have hu : ∃ u : Fin 3 → ℂ, u ≠ 0 ∧ swapFixed.map ((↑) : ℝ → ℂ) *ᵥ u = (-1 : ℂ) • u := by
    refine ⟨![1,-1,0], fun hz => ?_, ?_⟩
    · have := congrFun hz 0; norm_num at this
    · ext i; fin_cases i <;> norm_num [swapFixed, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hl : 0 < (swapFixed ^ 1) 2 2 := by rw [pow_one]; exact (one_pos : (0 : ℝ) < 1)
  have hne : (-1 : ℂ) ^ 1 ≠ 1 := by norm_num
  refine ⟨fun hi => ?_, hn, he, hr, hu, by simp [hr], hl, hne⟩
  have unreachable (k : ℕ) : (swapFixed ^ k) 2 0 = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_three]
      change 0 * _ + 0 * _ + 1 * (swapFixed ^ k) 2 0 = 0
      simpa using ih
  obtain ⟨k, -, hk⟩ := (irreducible_iff_walks.mp hi).2 2 0
  exact (unreachable k).not_gt hk


/-- The row at a vertex reads the next vertex of the cycle. -/
def cycle (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of fun i j => if i + 1 = j then 1 else 0

open scoped Fin.NatCast

/-- The `k`-th power of the unit shift on `Fin (n+1)` has entry one exactly from each `i` to `i+k` modulo `n+1`, and zero elsewhere. -/
theorem cycle_power (n k : ℕ) (i j : Fin (n+1)) :
    (cycle n ^ k) i j = if i + (k : Fin (n+1)) = j then 1 else 0 := by
  induction k generalizing i j with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    simp only [cycle, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Nat.cast_succ, ← add_assoc]

/-- The unit cyclic shift on `Fin (n+1)` is irreducible for every natural `n`. -/
theorem cycle_irreducible (n : ℕ) : (cycle n).IsIrreducible := by
  refine irreducible_iff_walks.mpr ⟨fun i j => ?_, fun i j => ?_⟩
  · simp only [cycle, Matrix.of_apply]
    split_ifs <;> norm_num
  · let d := j - i
    refine ⟨d.val + (n+1), by omega, ?_⟩
    rw [cycle_power]
    have hd : (d.val : Fin (n+1)) = d := Fin.ext (Nat.mod_eq_of_lt d.isLt)
    simp [Nat.cast_add, hd, d]

/-- The unit cyclic shift on `Fin (n+1)` has rate one. -/
theorem cycle_rate (n : ℕ) : rate (step (cycle n)) = 1 := by
  apply rate_eq_of_eigen (cycle_irreducible n).nonneg (v := fun _ => 1) (fun _ => one_pos)
  funext i
  simp [cycle, Matrix.mulVec, dotProduct]

/-- The unit shift on `Fin (n+1)` has a positive return at zero of length `k` iff `n+1` divides `k`. -/
theorem cycle_return_iff (n k : ℕ) : 0 < (cycle n ^ k) 0 0 ↔ n+1 ∣ k := by
  rw [cycle_power]
  by_cases hd : n+1 ∣ k <;> simp [hd]

/-- For the unit shift on a nonempty finite cycle, the peripheral eigenvalues are exactly the roots
of unity of the cycle length. Agreement with row RS's `ResidueSpectrum.compEigen_iff` on one cycle
is a recognition. Its `ResidueSpectrum.lean.txt` is stored text outside the build, so this proof
makes no call to it. -/
theorem cycle_peripheral (n : ℕ) (ω : ℂ) :
    (‖ω‖ = 1 ∧ ∃ u : Fin (n+1) → ℂ, u ≠ 0 ∧
      (cycle n).map ((↑) : ℝ → ℂ) *ᵥ u = ω • u) ↔ ω ^ (n+1) = 1 := by
  have criterion := peripheral_iff_closed (cycle_irreducible n) 0 ω
  rw [cycle_rate] at criterion
  simp only [Complex.ofReal_one, one_mul] at criterion
  apply criterion.trans
  constructor
  · intro hc
    exact hc _ ((cycle_return_iff n _).mpr (dvd_refl _))
  · intro he k hk
    obtain ⟨m, rfl⟩ := (cycle_return_iff n k).mp hk
    rw [pow_mul, he, one_pow]

/-! ## The period and the peripheral roots -/

/-- The period at `i` is the natural gcd of all exponents `k` with `(M ^ k) i i > 0`, including zero. -/
noncomputable def period (M : Matrix ι ι ℝ) (i : ι) : ℕ :=
  Nat.setGcd {k : ℕ | 0 < (M ^ k) i i}

omit [Nonempty ι] in
/-- If `(M ^ k) i i > 0`, the period at `i` divides `k`. -/
theorem period_dvd_return {i : ι} {k : ℕ} (hk : 0 < (M ^ k) i i) : period M i ∣ k :=
  Nat.setGcd_dvd_of_mem hk

omit [Nonempty ι] in
/-- A natural number divides the period at `i` iff it divides every exponent with a positive return entry at `i`. -/
theorem dvd_period_iff (i : ι) (d : ℕ) :
    d ∣ period M i ↔ ∀ k : ℕ, 0 < (M ^ k) i i → d ∣ k :=
  Nat.dvd_setGcd_iff

omit [Nonempty ι] in
/-- For an irreducible finite matrix, the period at every vertex is positive. -/
theorem period_pos (h : M.IsIrreducible) (i : ι) : 0 < period M i := by
  obtain ⟨k, hk, hp⟩ := (irreducible_iff_walks.mp h).2 i i
  exact Nat.pos_of_dvd_of_pos (period_dvd_return hp) hk

omit [Nonempty ι] in
/-- A complex number satisfies the return equations at `i` iff its power at the period of `i` is one. -/
theorem closed_iff_period_root (i : ι) (ω : ℂ) : ClosedAt M i ω ↔ ω ^ period M i = 1 := by
  simp only [ClosedAt, ← orderOf_dvd_iff_pow_eq_one, dvd_period_iff]

/-- For finite nonempty irreducible `M`, `ω` has norm one and `ρω` is a complex eigenvalue iff `ω` raised to the period at `i` is one. -/
theorem peripheral_iff_period_root (h : M.IsIrreducible) (i : ι) (ω : ℂ) :
    (‖ω‖ = 1 ∧ ∃ u : ι → ℂ, u ≠ 0 ∧ A *ᵥ u = ((ρ : ℂ) * ω) • u) ↔ ω ^ period M i = 1 :=
  (peripheral_iff_closed h i ω).trans (closed_iff_period_root i ω)

/-- For finite nonempty irreducible `M`, the complex eigenvalues of modulus `ρ` are exactly `ρ` times the roots of unity of order dividing the period at `i`. -/
theorem peripheral_spectrum_period (h : M.IsIrreducible) (i : ι) (lam : ℂ) :
    (‖lam‖ = ρ ∧ ∃ u : ι → ℂ, u ≠ 0 ∧ A *ᵥ u = lam • u) ↔
      ∃ ω : ℂ, lam = (ρ : ℂ) * ω ∧ ω ^ period M i = 1 := by
  rw [peripheral_spectrum h i]
  simp_rw [closed_iff_period_root]

omit [Nonempty ι] in
/-- All vertices of an irreducible finite matrix have the same period. -/
theorem period_eq (h : M.IsIrreducible) (i j : ι) : period M i = period M j := by
  have divides (a b : ι) : period M a ∣ period M b := by
    apply (dvd_period_iff b _).mpr
    intro k hk
    obtain ⟨p, -, hp⟩ := (irreducible_iff_walks.mp h).2 a b
    obtain ⟨q, -, hq⟩ := (irreducible_iff_walks.mp h).2 b a
    have d := period_dvd_return (walk_append h.nonneg hp hq)
    have dk := period_dvd_return (walk_append h.nonneg (walk_append h.nonneg hp hk) hq)
    rw [show p + k + q = (p + q) + k by omega] at dk
    exact (Nat.dvd_add_right d).mp dk
  exact Nat.dvd_antisymm (divides i j) (divides j i)

/-- For finite nonempty irreducible `M`, the set of complex eigenvalues of modulus `ρ` is finite and has cardinality equal to the period at any chosen vertex. -/
theorem peripheral_ncard (h : M.IsIrreducible) (i : ι) :
    Set.Finite {lam : ℂ | ‖lam‖ = ρ ∧ ∃ u : ι → ℂ, u ≠ 0 ∧ A *ᵥ u = lam • u} ∧
      Set.ncard {lam : ℂ | ‖lam‖ = ρ ∧ ∃ u : ι → ℂ, u ≠ 0 ∧ A *ᵥ u = lam • u} = period M i := by
  classical
  let roots := Polynomial.nthRootsFinset (period M i) (1 : ℂ)
  have eqSet : {lam : ℂ | ‖lam‖ = ρ ∧ ∃ u : ι → ℂ, u ≠ 0 ∧ A *ᵥ u = lam • u} =
      (fun ω : ℂ => (ρ : ℂ) * ω) '' (roots : Set ℂ) := by
    ext lam
    change (_ ∧ _) ↔ ∃ ω ∈ roots, (ρ : ℂ) * ω = lam
    rw [peripheral_spectrum_period h i]
    simp only [roots, Polynomial.mem_nthRootsFinset (period_pos h i)]
    exact exists_congr fun ω => ⟨fun ⟨e, hw⟩ => ⟨hw, e.symm⟩, fun ⟨hw, e⟩ => ⟨e.symm, hw⟩⟩
  have hr : (ρ : ℂ) ≠ 0 := by exact_mod_cast (irreducible_perron h).1.ne'
  rw [eqSet]
  refine ⟨roots.finite_toSet.image _, ?_⟩
  rw [Set.ncard_image_of_injective _ (mul_right_injective₀ hr), Set.ncard_coe_finset]
  exact (Complex.isPrimitiveRoot_exp _ (period_pos h i).ne').card_nthRootsFinset

/-! ## Additive lengths and primitivity -/

/-- For an additively closed set of naturals, every member of its additive monoid closure is zero or already belongs to the set. -/
theorem zero_or_mem_of_mem_closure {S : Set ℕ} (ha : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S)
    {n : ℕ} (hn : n ∈ AddSubmonoid.closure S) : n = 0 ∨ n ∈ S := by
  induction hn using AddSubmonoid.closure_induction with
  | mem x hx => exact Or.inr hx
  | zero => exact Or.inl rfl
  | add x y _ _ hx hy =>
    rcases hx with rfl | hx
    · simpa using hy
    rcases hy with rfl | hy
    · simpa using Or.inr hx
    exact Or.inr (ha _ hx _ hy)

/-- For an additively closed set of naturals, sufficiently large numbers belong to the set exactly when its gcd divides them. This follows from Mathlib’s `Nat.exists_mem_closure_of_ge` and `zero_or_mem_of_mem_closure`. -/
theorem eventual_mem_iff_gcd_dvd (S : Set ℕ) (ha : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) :
    ∃ N : ℕ, ∀ n ≥ N, n ∈ S ↔ Nat.setGcd S ∣ n := by
  obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge S
  refine ⟨N+1, fun n hn => ⟨Nat.setGcd_dvd_of_mem, fun hd => ?_⟩⟩
  exact (zero_or_mem_of_mem_closure ha (hN n (by omega) hd)).resolve_left (by omega)

omit [Nonempty ι] in
/-- For a finite nonnegative matrix, the sufficiently large return lengths at a vertex are exactly the multiples of its period. -/
theorem eventual_return_iff_period_dvd (hn : ∀ a b, 0 ≤ M a b) (i : ι) :
    ∃ N : ℕ, ∀ k ≥ N, 0 < (M ^ k) i i ↔ period M i ∣ k :=
  eventual_mem_iff_gcd_dvd {k : ℕ | 0 < (M ^ k) i i}
    (fun _ ha _ hb => walk_append hn ha hb)

omit [Nonempty ι] in
/-- At any vertex of a finite irreducible matrix with period `d`, every bound is exceeded by return lengths `k` and `k+d` whose gcd is `d`. -/
theorem period_attained_by_returns (h : M.IsIrreducible) (i : ι) (bound : ℕ) :
    ∃ k > bound, 0 < (M ^ k) i i ∧ 0 < (M ^ (k + period M i)) i i ∧
      Nat.gcd k (k + period M i) = period M i := by
  obtain ⟨N, hN⟩ := eventual_return_iff_period_dvd h.nonneg i
  let d := period M i
  let k := d * (N + bound + 1)
  have hbig : N + bound + 1 ≤ k := Nat.le_mul_of_pos_left _ (period_pos h i)
  have hd : d ∣ k := dvd_mul_right _ _
  have hd' : d ∣ k + d := dvd_add hd dvd_rfl
  refine ⟨k, by omega, (hN _ (by omega)).mpr hd, (hN (k+d) (by omega)).mpr hd', ?_⟩
  exact Nat.dvd_antisymm ((Nat.dvd_add_right (Nat.gcd_dvd_left k (k+d))).mp
    (Nat.gcd_dvd_right k (k+d))) (Nat.dvd_gcd hd hd')

/-- For a finite nonempty irreducible matrix, period one at a vertex makes every sufficiently high power entrywise positive. -/
theorem eventually_positive_power (h : M.IsIrreducible) (i₀ : ι) (h1 : period M i₀ = 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i j, 0 < (M ^ n) i j := by
  obtain ⟨N, hN⟩ := eventual_return_iff_period_dvd h.nonneg i₀
  choose a _ hA using fun i => (irreducible_iff_walks.mp h).2 i i₀
  choose b _ hB using (irreducible_iff_walks.mp h).2 i₀
  obtain ⟨iMax, hi⟩ := Finite.exists_max a
  obtain ⟨jMax, hj⟩ := Finite.exists_max b
  refine ⟨N + a iMax + b jMax, fun n hn i j => ?_⟩
  let r := n - (a i + b j)
  have er : a i + r + b j = n := by dsimp [r]; have := hi i; have := hj j; omega
  have hr : 0 < (M ^ r) i₀ i₀ := (hN r (by dsimp [r]; have := hi i; have := hj j; omega)).mpr
    (show period M i₀ ∣ r by rw [h1]; exact one_dvd _)
  rw [← er]
  exact walk_append h.nonneg (walk_append h.nonneg (hA i) hr) (hB j)

/-- A finite nonempty real matrix is primitive iff it is irreducible and has period one at the chosen vertex. -/
theorem primitive_iff_irreducible_period_one (i : ι) :
    M.IsPrimitive ↔ M.IsIrreducible ∧ period M i = 1 := by
  constructor
  · intro hp
    obtain ⟨k, -, hk⟩ := hp.exists_pos_pow
    obtain ⟨j, hj⟩ := positive_incoming hp.isIrreducible i
    have hret := walk_append hp.nonneg (hk i j) (show 0 < (M^1) j i by simpa using hj)
    exact ⟨hp.isIrreducible, Nat.dvd_one.mp ((Nat.dvd_add_right
      (period_dvd_return (hk i i))).mp (period_dvd_return hret))⟩
  · rintro ⟨hi, h1⟩
    obtain ⟨N, hn⟩ := eventually_positive_power hi i h1
    exact primitive_iff_positive_power.mpr ⟨hi.nonneg, N+1, Nat.succ_pos _, hn _ (by omega)⟩

/-- For a finite nonempty irreducible matrix, an entrywise positive power at positive exponent exists iff every eigenvalue of modulus the rate equals the rate. -/
theorem positive_power_iff_only_perron (h : M.IsIrreducible) (i : ι) :
    (∃ k > 0, ∀ a b, 0 < (M ^ k) a b) ↔
      ∀ lam : ℂ, ‖lam‖ = ρ → (∃ u : ι → ℂ, u ≠ 0 ∧ A *ᵥ u = lam • u) → lam = (ρ : ℂ) := by
  constructor
  · intro hp lam hl hu
    obtain ⟨ω, rfl, hc⟩ := (peripheral_spectrum h i lam).mp ⟨hl, hu⟩
    rw [((primitive_only_one (primitive_iff_positive_power.mpr ⟨h.nonneg, hp⟩) i).1.mp hc), mul_one]
  · intro honly
    have eqSet : {lam : ℂ | ‖lam‖ = ρ ∧ ∃ u : ι → ℂ, u ≠ 0 ∧ A *ᵥ u = lam • u} = {(ρ : ℂ)} := by
      ext lam
      constructor
      · rintro ⟨hl, hu⟩; exact honly lam hl hu
      · rintro (rfl : lam = (ρ : ℂ))
        apply (peripheral_spectrum_period h i _).mpr
        exact ⟨1, (mul_one _).symm, one_pow _⟩
    have hcard := (peripheral_ncard h i).2
    rw [eqSet, Set.ncard_singleton] at hcard
    exact (primitive_iff_irreducible_period_one i).mpr ⟨h, hcard.symm⟩ |>.exists_pos_pow

/-! ## Cyclic classes and examples -/

omit [Nonempty ι] in
/-- For finite irreducible `M`, walk lengths from the base label the vertices onto the residues modulo its period, with every positive edge adding one. This states the cyclic labelling and leaves block form after a permutation open. -/
theorem cyclic_classes (h : M.IsIrreducible) (i₀ : ι) :
    ∃ cls : ι → ZMod (period M i₀), Function.Surjective cls ∧
      (∀ j (k : ℕ), 0 < (M ^ k) i₀ j → cls j = (k : ZMod (period M i₀))) ∧
      ∀ i j, 0 < M i j → cls j = cls i + 1 := by
  let d := period M i₀
  letI : NeZero d := ⟨(period_pos h i₀).ne'⟩
  have paths := (irreducible_iff_walks.mp h).2
  choose k _ hk using paths i₀
  let cls (j : ι) : ZMod d := k j
  have label (j : ι) (l : ℕ) (hl : 0 < (M ^ l) i₀ j) : cls j = (l : ZMod d) := by
    obtain ⟨q, -, hq⟩ := paths j i₀
    have ret {m : ℕ} (hm : 0 < (M ^ m) i₀ j) : (m : ZMod d) + q = 0 := by
      rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      exact period_dvd_return (walk_append h.nonneg hm hq)
    exact _root_.add_right_cancel ((ret (hk j)).trans (ret hl).symm)
  have edge (i j : ι) (hij : 0 < M i j) : cls j = cls i + 1 := by
    have hp := walk_append h.nonneg (hk i) (show 0 < (M ^ 1) i j by simpa using hij)
    simpa [cls] using label j _ hp
  refine ⟨cls, ?_, label, edge⟩
  have reached (r : ℕ) : ∃ i, cls i = (r : ZMod d) := by
    induction r with
    | zero => exact ⟨i₀, label i₀ 0 (by simp)⟩
    | succ r ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨j, hj⟩ := positive_incoming h.transpose i
      exact ⟨j, by rw [edge i j hj, hi, Nat.cast_succ]⟩
  intro c
  obtain ⟨r, rfl⟩ := ZMod.natCast_zmod_surjective c
  exact reached r

omit [Nonempty ι] in
/-- For a finite irreducible matrix, one positive diagonal entry forces period one at every vertex. -/
theorem period_one_of_diagonal (h : M.IsIrreducible) {i : ι} (hi : 0 < M i i) (j : ι) :
    period M j = 1 := by
  rw [period_eq h j i]
  exact Nat.dvd_one.mp (period_dvd_return (show 0 < (M ^ 1) i i by simpa using hi))

/-- The period at every vertex of the unit shift on `Fin (n+1)` is `n+1`. -/
theorem cycle_period (n : ℕ) (i : Fin (n+1)) : period (cycle n) i = n+1 := by
  rw [period_eq (cycle_irreducible n) i 0]
  exact Nat.dvd_antisymm (period_dvd_return ((cycle_return_iff n _).mpr (dvd_refl _)))
    ((dvd_period_iff _ _).mpr fun k hk => (cycle_return_iff n k).mp hk)

/-- Both vertices of the two-kind swap have period two. -/
theorem swap_period (i : Fin 2) : period swap2 i = 2 := by
  have h : swap2 = cycle 1 := by ext a b; fin_cases a <;> fin_cases b <;> rfl
  rw [h]
  exact cycle_period 1 i

/-- The matrix with rows `(2,1)` and `(1,1)` is primitive, has period one at both vertices, and has rate `(3 + √5)/2`. -/
theorem golden_period (i : Fin 2) :
    let G : Matrix (Fin 2) (Fin 2) ℝ := !![2,1;1,1]
    G.IsPrimitive ∧ period G i = 1 ∧ rate (step G) = (3 + Real.sqrt 5) / 2 := by
  intro G
  have hg (a b : Fin 2) : 0 < G a b := by fin_cases a <;> fin_cases b <;> norm_num [G]
  have hp : G.IsPrimitive := primitive_iff_positive_power.mpr
    ⟨fun a b => (hg a b).le, 1, by decide, by simpa using hg⟩
  exact ⟨hp, period_one_of_diagonal hp.isIrreducible (hg i i) i, Perron.golden_rate⟩

/-! ## Algebraic multiplicity one of the Perron root -/

/-- For a finite nonempty irreducible nonnegative real matrix, the Perron root `rate (step M)`
is a simple root of the characteristic polynomial (`rootMultiplicity = 1`), proved by identifying
the maximal generalized eigenspace of `M` over `ℂ` with the 1-dimensional span of its positive
Perron eigenvector. -/
theorem perron_charpoly_simple_root (h : M.IsIrreducible) :
    M.charpoly.rootMultiplicity ρ = 1 := by
  obtain ⟨_, v, hv, he⟩ := irreducible_perron h
  let vC : ι → ℂ := fun i => (v i : ℂ)
  have hvC_ne : vC ≠ 0 := by
    intro h0
    let i₀ : ι := Classical.choice ‹Nonempty ι›
    have h0i : vC i₀ = 0 := congrFun h0 i₀
    exact (hv i₀).ne' (Complex.ofReal_eq_zero.mp h0i)
  have hAeig : A *ᵥ vC = (ρ : ℂ) • vC := by
    ext i
    have hi := congrFun he i
    simp only [vC, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
    exact_mod_cast hi
  have hlin (m : ℕ) :
      ((Matrix.toLin' A - (ρ : ℂ) • (1 : Module.End ℂ (ι → ℂ))) ^ m) =
        Matrix.toLin' ((A - (ρ : ℂ) • 1) ^ m) := by
    rw [Matrix.toLin'_pow, map_sub, map_smul, Matrix.toLin'_one, ← Module.End.one_eq_id]
  have hmax : Module.End.maxGenEigenspace (Matrix.toLin' A) (ρ : ℂ) = Submodule.span ℂ {vC} := by
    apply le_antisymm
    · intro u hu
      obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hu
      rw [hlin m, Matrix.toLin'_apply] at hm
      obtain ⟨c, rfl⟩ := irreducible_generalized h hv he m u hm
      exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton vC))
    · rw [Submodule.span_singleton_le_iff_mem]
      refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨1, ?_⟩
      rw [hlin 1, Matrix.toLin'_apply, pow_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, hAeig, sub_self]
  have hdim : Module.finrank ℂ (Module.End.maxGenEigenspace (Matrix.toLin' A) (ρ : ℂ)) = 1 := by
    rw [hmax, finrank_span_singleton hvC_ne]
  have hmap : A = M.map (algebraMap ℝ ℂ) := by
    ext i j
    rfl
  rw [Polynomial.eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective ρ,
    ← Matrix.charpoly_map, ← hmap, ← Matrix.charpoly_toLin',
    ← LinearMap.finrank_maxGenEigenspace_eq, Complex.coe_algebraMap]
  exact hdim

/-- Variant of `perron_charpoly_simple_root` taking any positive right eigenvector of `M`
(whose eigenvalue is forced to equal `rate (step M) > 0`). -/
theorem perron_charpoly_simple_root_of_eigen (h : M.IsIrreducible) {r : ℝ} {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (he : M *ᵥ v = r • v) :
    0 < r ∧ M.charpoly.rootMultiplicity r = 1 := by
  have hr : r = ρ := (rate_eq_of_eigen h.nonneg hv he).symm
  rw [hr]
  exact ⟨(irreducible_perron h).1, perron_charpoly_simple_root h⟩

/-- Reducibility wall for characteristic-polynomial simplicity: the reducible `2 × 2` identity
matrix has Perron root `1` with algebraic multiplicity `2 ≠ 1`. -/
theorem perron_reducible_double_root_wall :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).charpoly.rootMultiplicity 1 = 2 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ).charpoly.rootMultiplicity 1 ≠ 1 := by
  have hcp : (1 : Matrix (Fin 2) (Fin 2) ℝ).charpoly.rootMultiplicity 1 = 2 := by
    rw [Matrix.charpoly_one, Fintype.card_fin, ← Polynomial.C_1,
      Polynomial.rootMultiplicity_X_sub_C_pow]
  exact ⟨hcp, by omega⟩

end Becoming.Representation.PerronIrreducible
