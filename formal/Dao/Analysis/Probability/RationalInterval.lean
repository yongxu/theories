import Dao.Core.Kernel.Observation
import Dao.Core.Meta
import Dao.Analysis.Probability.Divergences
import Dao.Analysis.Probability.RationalStochastic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Rational Outward-Rounded Interval Slice & Transcendental Bracketing

**Main theorem.** `ratKlIntervalSound`: for rational finite distributions satisfying `AbsCont`, the computable outward-rounded interval `ratKlInterval n p q` encloses the real KL divergence `klDiv`.

Domain-free substrate formalizing the exact-rational `F7` interval arithmetic and transcendental
bracketing slice and its soundness homomorphism into `ℝ`,
`Dao.Analysis.Probability.Divergences.klDiv`, and
`Dao.Analysis.Quotients.QuantitativeLift` (`Real.exp μ - 1`):

1. **Rational Intervals & Outward Dyadic Rounding (`RatInterval`, `outwardRoundDyadic`,
   `outwardRoundDyadicSound`, `outwardRoundDyadicWidthLt`):**
   Exact rational intervals `[lo, hi]` with outward-rounded dyadic truncation `2^p` preserving
   containment unconditionally while bounding rounding inflation by `2 / 2^p`.
2. **Interval Arithmetic & Decidable Order (`intervalAddSound`, `intervalNegSound`,
   `intervalSubSound`, `intervalMulSound`, `intervalInvPosSound`, `intervalLtSound`,
   `intervalLeSound`, `intervalOverlapNotSepWitness`):**
   Zero-floating-point rational interval arithmetic and sound separation predicates (`intervalLt`
   and `intervalLe`), together with explicit overlapping-bracket ambiguity (`缺`).
3. **Analytic Taylor Bracketing for `exp` (`指`), `log` (`取对`), `etaStar`, and `klDiv`
   (`ratExpPt`, `ratExpIntervalSound`, `ratLogPt`, `ratLogIntervalSound`,
   `ratEtaStarIntervalSound`, `ratKlIntervalSound`):**
   Argument-reduced computable Taylor bounds built from Mathlib's `Real.exp_bound` and
   `Real.abs_log_sub_add_sum_range_le`, proving rigorous real containment for `Real.exp`,
   `Real.log`, the drift threshold `Real.exp μ - 1`, and finite-distribution Kullback–Leibler
   divergence `klDiv`.
-/

namespace Dao.Analysis.Probability.RationalInterval

open scoped BigOperators
open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Probability.RationalStochastic

/-! ## 1. Rational Intervals & Outward Dyadic Rounding -/

/-- Closed rational interval `[lo, hi]` with proof `lo ≤ hi`. -/
structure RatInterval where
  lo : ℚ
  hi : ℚ
  le : lo ≤ hi

/-- Extensionality for rational intervals. -/
theorem RatInterval.ext {I J : RatInterval} (hlo : I.lo = J.lo) (hhi : I.hi = J.hi) :
    I = J := by
  cases I
  cases J
  simp only [mk.injEq]
  exact ⟨hlo, hhi⟩

/-- Real containment predicate `x ∈ [I.lo, I.hi]`. -/
def RatInterval.mem (I : RatInterval) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

/-- Rational interval width `hi - lo`. -/
def RatInterval.width (I : RatInterval) : ℚ :=
  I.hi - I.lo

theorem RatInterval.widthNonneg (I : RatInterval) : 0 ≤ I.width :=
  sub_nonneg.mpr I.le

/-- Point interval `[q, q]`. -/
def intervalConst (q : ℚ) : RatInterval where
  lo := q
  hi := q
  le := le_rfl

theorem intervalConstMem (q : ℚ) : (intervalConst q).mem (q : ℝ) :=
  ⟨le_rfl, le_rfl⟩

/-- Outward dyadic rounding at binary grid resolution `2^p`: floors `lo` down and ceils `hi` up
on the grid `ℤ / 2^p`. -/
def outwardRoundDyadic (p : ℕ) (I : RatInterval) : RatInterval where
  lo := (Int.floor (I.lo * ((2 ^ p : ℕ) : ℚ)) : ℚ) / ((2 ^ p : ℕ) : ℚ)
  hi := (Int.ceil (I.hi * ((2 ^ p : ℕ) : ℚ)) : ℚ) / ((2 ^ p : ℕ) : ℚ)
  le := by
    have hs : (0 : ℚ) < ((2 ^ p : ℕ) : ℚ) := by positivity
    refine div_le_div_of_nonneg_right ?_ hs.le
    have h1 : ((Int.floor (I.lo * ((2 ^ p : ℕ) : ℚ)) : ℤ) : ℚ) ≤
        I.lo * ((2 ^ p : ℕ) : ℚ) := Int.floor_le _
    have h2 : I.lo * ((2 ^ p : ℕ) : ℚ) ≤ I.hi * ((2 ^ p : ℕ) : ℚ) :=
      mul_le_mul_of_nonneg_right I.le hs.le
    have h3 : I.hi * ((2 ^ p : ℕ) : ℚ) ≤
        ((Int.ceil (I.hi * ((2 ^ p : ℕ) : ℚ)) : ℤ) : ℚ) := Int.le_ceil _
    exact h1.trans (h2.trans h3)

/-- Outward dyadic rounding strictly widens or preserves rational endpoints. -/
theorem outwardRoundDyadicWidens (p : ℕ) (I : RatInterval) :
    (outwardRoundDyadic p I).lo ≤ I.lo ∧ I.hi ≤ (outwardRoundDyadic p I).hi := by
  have hs : (0 : ℚ) < ((2 ^ p : ℕ) : ℚ) := by positivity
  constructor
  · dsimp only [outwardRoundDyadic]
    rw [div_le_iff₀ hs]
    exact Int.floor_le _
  · dsimp only [outwardRoundDyadic]
    rw [le_div_iff₀ hs]
    exact Int.le_ceil _

/-- **Outward Dyadic Rounding Soundness (`outwardRoundDyadicSound`):**
real containment is preserved unconditionally by outward dyadic rounding at any resolution `p`. -/
theorem outwardRoundDyadicSound (p : ℕ) (I : RatInterval) {x : ℝ} (hx : I.mem x) :
    (outwardRoundDyadic p I).mem x := by
  have hw := outwardRoundDyadicWidens p I
  constructor
  · exact le_trans (Rat.cast_le.mpr hw.1) hx.1
  · exact le_trans hx.2 (Rat.cast_le.mpr hw.2)

/-- Width inflation from outward dyadic rounding at resolution `p` is strictly bounded by `2 / 2^p`. -/
theorem outwardRoundDyadicWidthLt (p : ℕ) (I : RatInterval) :
    (outwardRoundDyadic p I).width < I.width + 2 / ((2 ^ p : ℕ) : ℚ) := by
  have hs : (0 : ℚ) < ((2 ^ p : ℕ) : ℚ) := by positivity
  have hFloor : I.lo * ((2 ^ p : ℕ) : ℚ) - 1 <
      ((Int.floor (I.lo * ((2 ^ p : ℕ) : ℚ)) : ℤ) : ℚ) := Int.sub_one_lt_floor _
  have hCeil : ((Int.ceil (I.hi * ((2 ^ p : ℕ) : ℚ)) : ℤ) : ℚ) <
      I.hi * ((2 ^ p : ℕ) : ℚ) + 1 := Int.ceil_lt_add_one _
  have hLo : I.lo - 1 / ((2 ^ p : ℕ) : ℚ) < (outwardRoundDyadic p I).lo := by
    dsimp only [outwardRoundDyadic]
    have h1 : (I.lo * ((2 ^ p : ℕ) : ℚ) - 1) / ((2 ^ p : ℕ) : ℚ) <
        ((Int.floor (I.lo * ((2 ^ p : ℕ) : ℚ)) : ℤ) : ℚ) / ((2 ^ p : ℕ) : ℚ) :=
      div_lt_div_of_pos_right hFloor hs
    have hEq : (I.lo * ((2 ^ p : ℕ) : ℚ) - 1) / ((2 ^ p : ℕ) : ℚ) =
        I.lo - 1 / ((2 ^ p : ℕ) : ℚ) := by
      field_simp [hs.ne']
    rwa [hEq] at h1
  have hHi : (outwardRoundDyadic p I).hi < I.hi + 1 / ((2 ^ p : ℕ) : ℚ) := by
    dsimp only [outwardRoundDyadic]
    have h1 : ((Int.ceil (I.hi * ((2 ^ p : ℕ) : ℚ)) : ℤ) : ℚ) / ((2 ^ p : ℕ) : ℚ) <
        (I.hi * ((2 ^ p : ℕ) : ℚ) + 1) / ((2 ^ p : ℕ) : ℚ) :=
      div_lt_div_of_pos_right hCeil hs
    have hEq : (I.hi * ((2 ^ p : ℕ) : ℚ) + 1) / ((2 ^ p : ℕ) : ℚ) =
        I.hi + 1 / ((2 ^ p : ℕ) : ℚ) := by
      field_simp [hs.ne']
    rwa [hEq] at h1
  have hTwo : (2 : ℚ) / ((2 ^ p : ℕ) : ℚ) = 1 / ((2 ^ p : ℕ) : ℚ) + 1 / ((2 ^ p : ℕ) : ℚ) := by ring
  change (outwardRoundDyadic p I).hi - (outwardRoundDyadic p I).lo <
    (I.hi - I.lo) + 2 / ((2 ^ p : ℕ) : ℚ)
  linarith [hLo, hHi, hTwo]

/-! ## 2. Exact Rational Interval Arithmetic & Decidable Separation -/

def intervalAdd (I J : RatInterval) : RatInterval where
  lo := I.lo + J.lo
  hi := I.hi + J.hi
  le := add_le_add I.le J.le

theorem intervalAddSound (I J : RatInterval) {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (intervalAdd I J).mem (x + y) := by
  constructor
  · rw [intervalAdd, Rat.cast_add]
    exact add_le_add hx.1 hy.1
  · rw [intervalAdd, Rat.cast_add]
    exact add_le_add hx.2 hy.2

def intervalNeg (I : RatInterval) : RatInterval where
  lo := -I.hi
  hi := -I.lo
  le := neg_le_neg I.le

theorem intervalNegSound (I : RatInterval) {x : ℝ} (hx : I.mem x) :
    (intervalNeg I).mem (-x) := by
  constructor
  · rw [intervalNeg, Rat.cast_neg]
    exact neg_le_neg hx.2
  · rw [intervalNeg, Rat.cast_neg]
    exact neg_le_neg hx.1

def intervalSub (I J : RatInterval) : RatInterval :=
  intervalAdd I (intervalNeg J)

theorem intervalSubSound (I J : RatInterval) {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (intervalSub I J).mem (x - y) := by
  rw [sub_eq_add_neg]
  exact intervalAddSound I (intervalNeg J) hx (intervalNegSound J hy)

private def minFour (a b c d : ℚ) : ℚ :=
  min (min a b) (min c d)

private def maxFour (a b c d : ℚ) : ℚ :=
  max (max a b) (max c d)

private theorem minFourLeMaxFour (a b c d : ℚ) : minFour a b c d ≤ maxFour a b c d := by
  dsimp only [minFour, maxFour]
  exact (min_le_left _ _).trans ((min_le_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))

private theorem realMulBetweenEndpoints {a b x k : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    min (a * k) (b * k) ≤ x * k ∧ x * k ≤ max (a * k) (b * k) := by
  rcases le_total 0 k with hk | hk
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right ha hk),
      le_max_of_le_right (mul_le_mul_of_nonneg_right hb hk)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right hb hk),
      le_max_of_le_left (mul_le_mul_of_nonpos_right ha hk)⟩

def intervalMul (I J : RatInterval) : RatInterval where
  lo := minFour (I.lo * J.lo) (I.lo * J.hi) (I.hi * J.lo) (I.hi * J.hi)
  hi := maxFour (I.lo * J.lo) (I.lo * J.hi) (I.hi * J.lo) (I.hi * J.hi)
  le := minFourLeMaxFour _ _ _ _

theorem intervalMulSound (I J : RatInterval) {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (intervalMul I J).mem (x * y) := by
  have hxy := realMulBetweenEndpoints hx.1 hx.2 (k := y)
  have hay := realMulBetweenEndpoints hy.1 hy.2 (k := (I.lo : ℝ))
  have hby := realMulBetweenEndpoints hy.1 hy.2 (k := (I.hi : ℝ))
  rw [mul_comm (J.lo : ℝ), mul_comm (J.hi : ℝ)] at hay hby
  rw [mul_comm y (I.lo : ℝ)] at hay
  rw [mul_comm y (I.hi : ℝ)] at hby
  constructor
  · dsimp only [intervalMul, minFour]
    push_cast
    refine le_trans ?_ hxy.1
    refine le_min ?_ ?_
    · exact le_trans (min_le_left _ _) hay.1
    · exact le_trans (min_le_right _ _) hby.1
  · dsimp only [intervalMul, maxFour]
    push_cast
    refine le_trans hxy.2 ?_
    refine max_le ?_ ?_
    · exact le_trans hay.2 (le_max_left _ _)
    · exact le_trans hby.2 (le_max_right _ _)

def intervalFinsetSum {ι : Type*} (s : Finset ι) (f : ι → RatInterval) : RatInterval where
  lo := ∑ i ∈ s, (f i).lo
  hi := ∑ i ∈ s, (f i).hi
  le := Finset.sum_le_sum fun i _ => (f i).le

theorem intervalFinsetSumSound {ι : Type*} (s : Finset ι) (f : ι → RatInterval) (g : ι → ℝ)
    (hg : ∀ i ∈ s, (f i).mem (g i)) :
    (intervalFinsetSum s f).mem (∑ i ∈ s, g i) := by
  constructor
  · dsimp only [intervalFinsetSum]
    rw [Rat.cast_sum]
    exact Finset.sum_le_sum fun i hi => (hg i hi).1
  · dsimp only [intervalFinsetSum]
    rw [Rat.cast_sum]
    exact Finset.sum_le_sum fun i hi => (hg i hi).2

/-- Strictly positive reciprocal interval `[hi⁻¹, lo⁻¹]` when `0 < I.lo`. -/
def intervalInvPos (I : RatInterval) (hpos : 0 < I.lo) : RatInterval where
  lo := I.hi⁻¹
  hi := I.lo⁻¹
  le := inv_anti₀ hpos I.le

theorem intervalInvPosSound (I : RatInterval) (hpos : 0 < I.lo) {x : ℝ} (hx : I.mem x) :
    (intervalInvPos I hpos).mem x⁻¹ := by
  have hxPos : 0 < x := lt_of_lt_of_le (Rat.cast_pos.mpr hpos) hx.1
  constructor
  · dsimp only [intervalInvPos]
    rw [Rat.cast_inv]
    exact inv_anti₀ hxPos hx.2
  · dsimp only [intervalInvPos]
    rw [Rat.cast_inv]
    exact inv_anti₀ (Rat.cast_pos.mpr hpos) hx.1

/-- Decidable strict separation `I.hi < J.lo`. -/
def intervalLt (I J : RatInterval) : Bool :=
  decide (I.hi < J.lo)

/-- Decidable weak separation `I.hi ≤ J.lo`. -/
def intervalLe (I J : RatInterval) : Bool :=
  decide (I.hi ≤ J.lo)

/-- Soundness of decidable strict interval comparison (`intervalLtSound`). -/
theorem intervalLtSound {I J : RatInterval} (h : intervalLt I J = true)
    {x y : ℝ} (hx : I.mem x) (hy : J.mem y) : x < y := by
  have hq : I.hi < J.lo := of_decide_eq_true h
  have hr : (I.hi : ℝ) < (J.lo : ℝ) := Rat.cast_lt.mpr hq
  exact lt_of_le_of_lt hx.2 (lt_of_lt_of_le hr hy.1)

/-- Soundness of decidable non-strict interval comparison (`intervalLeSound`). -/
theorem intervalLeSound {I J : RatInterval} (h : intervalLe I J = true)
    {x y : ℝ} (hx : I.mem x) (hy : J.mem y) : x ≤ y := by
  have hq : I.hi ≤ J.lo := of_decide_eq_true h
  have hr : (I.hi : ℝ) ≤ (J.lo : ℝ) := Rat.cast_le.mpr hq
  exact le_trans hx.2 (le_trans hr hy.1)

/-- **Interval Overlap Unresolved Witness (`intervalOverlapNotSepWitness`, P1 obstruction):**
when two rational intervals overlap (`¬ intervalLt I J` and `¬ intervalLt J I`), `I` and `J`
contain ordered real pairs in both directions (`x₁ < y₁` and `y₂ < x₂`), witnessing why `F7` emits
`缺` rather than guessing an order. -/
@[pillar P1 obstruction]
theorem intervalOverlapNotSepWitness :
    let I : RatInterval := ⟨0, 1, by norm_num⟩
    let J : RatInterval := ⟨1 / 2, 3 / 2, by norm_num⟩
    intervalLt I J = false ∧ intervalLt J I = false ∧
    I.mem (0 : ℝ) ∧ J.mem (1 : ℝ) ∧ (0 : ℝ) < 1 ∧
    I.mem (1 : ℝ) ∧ J.mem (1 / 2 : ℝ) ∧ ((1 / 2 : ℝ) < 1) := by
  refine ⟨by unfold intervalLt; norm_num, by unfold intervalLt; norm_num, ?_⟩
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩

/-! ## 3. Computable Taylor Bounds for `exp` (`指`), `log` (`取对`), `η*` & `klDiv` -/

/-- Argument-reduction integer divisor `k ≥ 1` ensuring `|x / k| ≤ 1` for every `x : ℚ`. -/
def ratScaleExp (x : ℚ) : ℕ :=
  Int.natAbs x.num + 1

theorem ratScaleExpPos (x : ℚ) : 0 < ratScaleExp x :=
  Nat.succ_pos _

theorem ratDivScaleExpAbsLeOne (x : ℚ) : |x / (ratScaleExp x : ℚ)| ≤ 1 := by
  have hkPos : (0 : ℚ) < (ratScaleExp x : ℚ) := by
    exact Nat.cast_pos.mpr (ratScaleExpPos x)
  rw [abs_div, abs_of_pos hkPos, div_le_one hkPos]
  have hden : (1 : ℚ) ≤ (x.den : ℚ) := by exact_mod_cast x.pos
  have hAbsLeNum : |x| ≤ (Int.natAbs x.num : ℚ) := by
    have hNumAbs : |(x.num : ℚ)| = (Int.natAbs x.num : ℚ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hxEq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    have hdenPos : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.pos
    conv_lhs => rw [hxEq]
    rw [abs_div, hNumAbs, abs_of_pos hdenPos]
    exact div_le_self (Nat.cast_nonneg _) hden
  have hNumLt : (Int.natAbs x.num : ℚ) ≤ (ratScaleExp x : ℚ) := by
    dsimp only [ratScaleExp]
    push_cast
    linarith
  exact hAbsLeNum.trans hNumLt

/-- Partial sum of the exponential Taylor series up to degree `n - 1`. -/
def taylorExpPoly (n : ℕ) (u : ℚ) : ℚ :=
  ∑ m ∈ Finset.range n, u ^ m / (m.factorial : ℚ)

/-- Remainder bound from `Real.exp_bound` for `|u| ≤ 1` and `n ≥ 1`. -/
def taylorExpErr (n : ℕ) (u : ℚ) : ℚ :=
  |u| ^ n * ((n + 1 : ℚ) / ((n.factorial : ℚ) * (n : ℚ)))

/-- Lower endpoint of reduced `[lo_u, hi_u]` for `Real.exp (x / k)`. -/
def ratExpPtLoU (x : ℚ) (n : ℕ) : ℚ :=
  let u := x / (ratScaleExp x : ℚ)
  max (0 : ℚ) (taylorExpPoly (n + 1) u - taylorExpErr (n + 1) u)

/-- Upper endpoint of reduced `[lo_u, hi_u]` for `Real.exp (x / k)`. -/
def ratExpPtHiU (x : ℚ) (n : ℕ) : ℚ :=
  let u := x / (ratScaleExp x : ℚ)
  max (0 : ℚ) (taylorExpPoly (n + 1) u + taylorExpErr (n + 1) u)

private theorem taylorExpErrNonneg (n : ℕ) (u : ℚ) : 0 ≤ taylorExpErr n u := by
  dsimp only [taylorExpErr]
  refine mul_nonneg (pow_nonneg (abs_nonneg u) n) ?_
  refine div_nonneg ?_ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact add_nonneg (Nat.cast_nonneg n) (by norm_num)

/-- Point rational interval bracket for `Real.exp (x : ℝ)` using `n + 1` Taylor terms after
scaling `u = x / k` into `[-1, 1]`. -/
def ratExpPt (x : ℚ) (n : ℕ) : RatInterval where
  lo := (ratExpPtLoU x n) ^ (ratScaleExp x)
  hi := (ratExpPtHiU x n) ^ (ratScaleExp x)
  le := by
    have hlo0 : 0 ≤ ratExpPtLoU x n := le_max_left _ _
    have herr0 : 0 ≤ taylorExpErr (n + 1) (x / (ratScaleExp x : ℚ)) :=
      taylorExpErrNonneg (n + 1) _
    have hlohi : ratExpPtLoU x n ≤ ratExpPtHiU x n := by
      dsimp only [ratExpPtLoU, ratExpPtHiU]
      exact max_le_max_left 0 (by linarith [herr0])
    exact pow_le_pow_left₀ hlo0 hlohi (ratScaleExp x)

/-- Exact soundness of `ratExpPt`: `Real.exp (x : ℝ) ∈ ratExpPt x n`. -/
theorem ratExpPtSound (x : ℚ) (n : ℕ) : (ratExpPt x n).mem (Real.exp (x : ℝ)) := by
  have hkPos : (ratScaleExp x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ratScaleExpPos x).ne'
  have huAbs : |((x / (ratScaleExp x : ℚ) : ℚ) : ℝ)| ≤ 1 := by
    have hq := ratDivScaleExpAbsLeOne x
    have hqR : (|x / (ratScaleExp x : ℚ)| : ℝ) ≤ (1 : ℝ) := by exact_mod_cast hq
    simpa [Rat.cast_abs] using hqR
  have hBound := Real.exp_bound huAbs (Nat.succ_pos n)
  have hCastPoly : (taylorExpPoly (n + 1) (x / (ratScaleExp x : ℚ)) : ℝ) =
      ∑ m ∈ Finset.range (n + 1), ((x / (ratScaleExp x : ℚ) : ℚ) : ℝ) ^ m / (m.factorial : ℝ) := by
    dsimp only [taylorExpPoly]
    rw [Rat.cast_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    push_cast
    rfl
  have hCastErr : (taylorExpErr (n + 1) (x / (ratScaleExp x : ℚ)) : ℝ) =
      |((x / (ratScaleExp x : ℚ) : ℚ) : ℝ)| ^ (n + 1) *
        ((((n + 1).succ : ℕ) : ℝ) / (((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ))) := by
    dsimp only [taylorExpErr]
    push_cast
    rfl
  rw [← hCastPoly, ← hCastErr] at hBound
  have hBounds :
      ((taylorExpPoly (n + 1) (x / (ratScaleExp x : ℚ)) -
          taylorExpErr (n + 1) (x / (ratScaleExp x : ℚ)) : ℚ) : ℝ) ≤
        Real.exp ((x / (ratScaleExp x : ℚ) : ℚ) : ℝ) ∧
      Real.exp ((x / (ratScaleExp x : ℚ) : ℚ) : ℝ) ≤
        ((taylorExpPoly (n + 1) (x / (ratScaleExp x : ℚ)) +
          taylorExpErr (n + 1) (x / (ratScaleExp x : ℚ)) : ℚ) : ℝ) := by
    have habs := abs_sub_le_iff.mp hBound
    rw [Rat.cast_sub, Rat.cast_add]
    constructor <;> linarith [habs.1, habs.2]
  have hExpPos : 0 ≤ Real.exp ((x / (ratScaleExp x : ℚ) : ℚ) : ℝ) := (Real.exp_pos _).le
  have hLoU : (ratExpPtLoU x n : ℝ) ≤ Real.exp ((x / (ratScaleExp x : ℚ) : ℚ) : ℝ) := by
    dsimp only [ratExpPtLoU]
    rw [Rat.cast_max, Rat.cast_zero]
    exact max_le hExpPos hBounds.1
  have hHiU : Real.exp ((x / (ratScaleExp x : ℚ) : ℚ) : ℝ) ≤ (ratExpPtHiU x n : ℝ) := by
    dsimp only [ratExpPtHiU]
    rw [Rat.cast_max, Rat.cast_zero]
    exact le_max_of_le_right hBounds.2
  have hExpPow : Real.exp (x : ℝ) = (Real.exp ((x / (ratScaleExp x : ℚ) : ℚ) : ℝ)) ^ (ratScaleExp x) := by
    have hxEq : (x : ℝ) = (ratScaleExp x : ℝ) * ((x / (ratScaleExp x : ℚ) : ℚ) : ℝ) := by
      rw [Rat.cast_div, Rat.cast_natCast]
      field_simp [hkPos]
    rw [hxEq, Real.exp_nat_mul]
  have hLo0 : (0 : ℝ) ≤ (ratExpPtLoU x n : ℝ) := Rat.cast_nonneg.mpr (le_max_left _ _)
  constructor
  · change ((ratExpPtLoU x n ^ ratScaleExp x : ℚ) : ℝ) ≤ Real.exp (x : ℝ)
    rw [Rat.cast_pow, hExpPow]
    exact pow_le_pow_left₀ hLo0 hLoU (ratScaleExp x)
  · change Real.exp (x : ℝ) ≤ ((ratExpPtHiU x n ^ ratScaleExp x : ℚ) : ℝ)
    rw [Rat.cast_pow, hExpPow]
    exact pow_le_pow_left₀ hExpPos hHiU (ratScaleExp x)

/-- Monotone interval lift of `Real.exp` over `[I.lo, I.hi]`. -/
def ratExpInterval (I : RatInterval) (n : ℕ) : RatInterval where
  lo := (ratExpPt I.lo n).lo
  hi := (ratExpPt I.hi n).hi
  le := by
    have hlo := (ratExpPtSound I.lo n).1
    have hhi := (ratExpPtSound I.hi n).2
    have hmono : Real.exp (I.lo : ℝ) ≤ Real.exp (I.hi : ℝ) :=
      Real.exp_le_exp.mpr (Rat.cast_le.mpr I.le)
    exact Rat.cast_le.mp (hlo.trans (hmono.trans hhi))

/-- **`指` Soundness (`ratExpIntervalSound`):** `x ∈ I → Real.exp x ∈ ratExpInterval I n`. -/
theorem ratExpIntervalSound (I : RatInterval) (n : ℕ) {x : ℝ} (hx : I.mem x) :
    (ratExpInterval I n).mem (Real.exp x) := by
  have hlo := (ratExpPtSound I.lo n).1
  have hhi := (ratExpPtSound I.hi n).2
  constructor
  · exact hlo.trans (Real.exp_le_exp.mpr hx.1)
  · exact (Real.exp_le_exp.mpr hx.2).trans hhi

/-- Cayley transform `u = (y - 1) / (y + 1)` mapping `(0, ∞)` strictly into `(-1, 1)`. -/
def cayleyParam (y : ℚ) : ℚ :=
  (y - 1) / (y + 1)

theorem cayleyParamAbsLtOne {y : ℚ} (hy : 0 < y) : |cayleyParam y| < 1 := by
  have hden : 0 < y + 1 := by linarith
  dsimp only [cayleyParam]
  rw [abs_div, abs_of_pos hden, div_lt_one hden, abs_lt]
  constructor <;> linarith

/-- Partial power series sum `∑_{i < n} z^(i+1) / (i+1)`. -/
def taylorLogSum (n : ℕ) (z : ℚ) : ℚ :=
  ∑ i ∈ Finset.range n, z ^ (i + 1) / ((i + 1 : ℕ) : ℚ)

/-- Alternating series remainder bound `2 * |u|^(n+1) / (1 - |u|)` for `log y = log(1+u) - log(1-u)`. -/
def taylorLogRad (n : ℕ) (u : ℚ) : ℚ :=
  2 * (|u| ^ (n + 1) / (1 - |u|))

/-- Center of the symmetric Cayley series approximation for `Real.log (y : ℝ)`. -/
def ratLogCenter (y : ℚ) (n : ℕ) : ℚ :=
  taylorLogSum n (cayleyParam y) - taylorLogSum n (-cayleyParam y)

private theorem taylorLogRadNonneg {y : ℚ} (hy : 0 < y) (n : ℕ) :
    0 ≤ taylorLogRad n (cayleyParam y) := by
  have h1u : 0 < 1 - |cayleyParam y| := sub_pos.mpr (cayleyParamAbsLtOne hy)
  dsimp only [taylorLogRad]
  exact mul_nonneg (by norm_num) (div_nonneg (pow_nonneg (abs_nonneg _) _) h1u.le)

/-- Point rational interval bracket for `Real.log (y : ℝ)` (`0 < y`) via `u = (y - 1)/(y + 1)`. -/
def ratLogPt (y : ℚ) (hy : 0 < y) (n : ℕ) : RatInterval where
  lo := ratLogCenter y n - taylorLogRad n (cayleyParam y)
  hi := ratLogCenter y n + taylorLogRad n (cayleyParam y)
  le := by
    have hrad := taylorLogRadNonneg hy n
    linarith

/-- Exact soundness of `ratLogPt`: for any `0 < y : ℚ`, `Real.log (y : ℝ) ∈ ratLogPt y hy n`. -/
theorem ratLogPtSound (y : ℚ) (hy : 0 < y) (n : ℕ) :
    (ratLogPt y hy n).mem (Real.log (y : ℝ)) := by
  have huLt : |(cayleyParam y : ℝ)| < 1 := by
    have hq : (|cayleyParam y| : ℝ) < (1 : ℝ) := by exact_mod_cast cayleyParamAbsLtOne hy
    simpa [Rat.cast_abs] using hq
  have hnegULt : |(-(cayleyParam y : ℝ))| < 1 := by simpa [abs_neg] using huLt
  have h1 := Real.abs_log_sub_add_sum_range_le huLt n
  have h2 := Real.abs_log_sub_add_sum_range_le hnegULt n
  have hCastSumPos : (taylorLogSum n (cayleyParam y) : ℝ) =
      ∑ i ∈ Finset.range n, (cayleyParam y : ℝ) ^ (i + 1) / ((i : ℝ) + 1) := by
    dsimp only [taylorLogSum]
    rw [Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    rfl
  have hCastSumNeg : (taylorLogSum n (-cayleyParam y) : ℝ) =
      ∑ i ∈ Finset.range n, (-(cayleyParam y : ℝ)) ^ (i + 1) / ((i : ℝ) + 1) := by
    dsimp only [taylorLogSum]
    rw [Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    rfl
  have hyPosR : (0 : ℝ) < (y : ℝ) := Rat.cast_pos.mpr hy
  have hy1Pos : (0 : ℝ) < (y : ℝ) + 1 := by linarith
  have hOnePlus : (1 : ℝ) - (-(cayleyParam y : ℝ)) = 2 * (y : ℝ) / ((y : ℝ) + 1) := by
    dsimp only [cayleyParam]
    push_cast
    field_simp [hy1Pos.ne']
    ring
  have hOneMinus : (1 : ℝ) - (cayleyParam y : ℝ) = 2 / ((y : ℝ) + 1) := by
    dsimp only [cayleyParam]
    push_cast
    field_simp [hy1Pos.ne']
    ring
  have hLogId : Real.log (y : ℝ) =
      Real.log (1 - (-(cayleyParam y : ℝ))) - Real.log (1 - (cayleyParam y : ℝ)) := by
    rw [hOnePlus, hOneMinus, Real.log_div (by positivity) hy1Pos.ne',
      Real.log_div (by positivity) hy1Pos.ne', Real.log_mul (by norm_num) hyPosR.ne']
    ring
  have hErr : |Real.log (y : ℝ) - (ratLogCenter y n : ℝ)| ≤
      (taylorLogRad n (cayleyParam y) : ℝ) := by
    have hCenterR : (ratLogCenter y n : ℝ) =
        (∑ i ∈ Finset.range n, (cayleyParam y : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) -
        (∑ i ∈ Finset.range n, (-(cayleyParam y : ℝ)) ^ (i + 1) / ((i : ℝ) + 1)) := by
      dsimp only [ratLogCenter]
      rw [Rat.cast_sub, hCastSumPos, hCastSumNeg]
    have hRadR : (taylorLogRad n (cayleyParam y) : ℝ) =
        2 * (|(cayleyParam y : ℝ)| ^ (n + 1) / (1 - |(cayleyParam y : ℝ)|)) := by
      dsimp only [taylorLogRad]
      push_cast
      rfl
    have hSplit : Real.log (y : ℝ) - (ratLogCenter y n : ℝ) =
        ((∑ i ∈ Finset.range n, (-(cayleyParam y : ℝ)) ^ (i + 1) / ((i : ℝ) + 1)) +
          Real.log (1 - (-(cayleyParam y : ℝ)))) -
        ((∑ i ∈ Finset.range n, (cayleyParam y : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) +
          Real.log (1 - (cayleyParam y : ℝ))) := by
      rw [hLogId, hCenterR]
      ring
    rw [hSplit, hRadR]
    have h1' : |(∑ i ∈ Finset.range n, (cayleyParam y : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) +
        Real.log (1 - (cayleyParam y : ℝ))| ≤
        |(cayleyParam y : ℝ)| ^ (n + 1) / (1 - |(cayleyParam y : ℝ)|) := h1
    have h2' : |(∑ i ∈ Finset.range n, (-(cayleyParam y : ℝ)) ^ (i + 1) / ((i : ℝ) + 1)) +
        Real.log (1 - (-(cayleyParam y : ℝ)))| ≤
        |(cayleyParam y : ℝ)| ^ (n + 1) / (1 - |(cayleyParam y : ℝ)|) := by
      simpa [abs_neg] using h2
    calc
      |((∑ i ∈ Finset.range n, (-(cayleyParam y : ℝ)) ^ (i + 1) / ((i : ℝ) + 1)) +
            Real.log (1 - (-(cayleyParam y : ℝ)))) -
          ((∑ i ∈ Finset.range n, (cayleyParam y : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) +
            Real.log (1 - (cayleyParam y : ℝ)))|
          ≤ |(∑ i ∈ Finset.range n, (-(cayleyParam y : ℝ)) ^ (i + 1) / ((i : ℝ) + 1)) +
              Real.log (1 - (-(cayleyParam y : ℝ)))| +
            |(∑ i ∈ Finset.range n, (cayleyParam y : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) +
              Real.log (1 - (cayleyParam y : ℝ))| := abs_sub _ _
      _ ≤ |(cayleyParam y : ℝ)| ^ (n + 1) / (1 - |(cayleyParam y : ℝ)|) +
            |(cayleyParam y : ℝ)| ^ (n + 1) / (1 - |(cayleyParam y : ℝ)|) := add_le_add h2' h1'
      _ = 2 * (|(cayleyParam y : ℝ)| ^ (n + 1) / (1 - |(cayleyParam y : ℝ)|)) := by ring
  have habs := abs_sub_le_iff.mp hErr
  constructor
  · change ((ratLogCenter y n - taylorLogRad n (cayleyParam y) : ℚ) : ℝ) ≤ Real.log (y : ℝ)
    push_cast
    linarith [habs.1]
  · change Real.log (y : ℝ) ≤ ((ratLogCenter y n + taylorLogRad n (cayleyParam y) : ℚ) : ℝ)
    push_cast
    linarith [habs.2]

/-- Monotone interval lift of `Real.log` on strictly positive intervals `0 < I.lo`. -/
def ratLogInterval (I : RatInterval) (hpos : 0 < I.lo) (n : ℕ) : RatInterval where
  lo := (ratLogPt I.lo hpos n).lo
  hi := (ratLogPt I.hi (lt_of_lt_of_le hpos I.le) n).hi
  le := by
    have hlo := (ratLogPtSound I.lo hpos n).1
    have hhi := (ratLogPtSound I.hi (lt_of_lt_of_le hpos I.le) n).2
    have hmono : Real.log (I.lo : ℝ) ≤ Real.log (I.hi : ℝ) :=
      Real.log_le_log (Rat.cast_pos.mpr hpos) (Rat.cast_le.mpr I.le)
    exact Rat.cast_le.mp (hlo.trans (hmono.trans hhi))

/-- **`取对` Soundness (`ratLogIntervalSound`):** `x ∈ I → Real.log x ∈ ratLogInterval I hpos n`. -/
theorem ratLogIntervalSound (I : RatInterval) (hpos : 0 < I.lo) (n : ℕ)
    {x : ℝ} (hx : I.mem x) :
    (ratLogInterval I hpos n).mem (Real.log x) := by
  have hlo := (ratLogPtSound I.lo hpos n).1
  have hhi := (ratLogPtSound I.hi (lt_of_lt_of_le hpos I.le) n).2
  have hxPos : 0 < x := lt_of_lt_of_le (Rat.cast_pos.mpr hpos) hx.1
  constructor
  · exact hlo.trans (Real.log_le_log (Rat.cast_pos.mpr hpos) hx.1)
  · exact (Real.log_le_log hxPos hx.2).trans hhi

/-- Rational interval bracket for the drift breakdown threshold `η*(μ) = e^μ - 1`. -/
def ratEtaStarInterval (μ : RatInterval) (n : ℕ) : RatInterval :=
  intervalSub (ratExpInterval μ n) (intervalConst 1)

/-- **`η* = e^μ - 1` Bracket Soundness (`ratEtaStarIntervalSound`, P2 construction):**
any `x ∈ μ` satisfies `Real.exp x - 1 ∈ ratEtaStarInterval μ n`. -/
@[pillar P2 construction]
theorem ratEtaStarIntervalSound (μ : RatInterval) (n : ℕ) {x : ℝ} (hx : μ.mem x) :
    (ratEtaStarInterval μ n).mem (Real.exp x - 1) := by
  simpa using intervalSubSound (ratExpInterval μ n) (intervalConst 1)
    (ratExpIntervalSound μ n hx) (intervalConstMem 1)

/-- Rational interval bracket for a single KL summand `p_i * (log p_i - log q_i)`. -/
def ratKlTermInterval (n : ℕ) (pi qi : ℚ) : RatInterval :=
  if hp : 0 < pi then
    if hq : 0 < qi then
      intervalMul (intervalConst pi) (intervalSub (ratLogPt pi hp n) (ratLogPt qi hq n))
    else
      intervalConst 0
  else
    intervalConst 0

/-- Rational interval bracket for finite-distribution Kullback–Leibler divergence `klDiv p q`. -/
def ratKlInterval {α : Type*} [Fintype α] (n : ℕ) (p q : RatFinDist α) : RatInterval :=
  intervalFinsetSum Finset.univ (fun a => ratKlTermInterval n (p.w a) (q.w a))

/-- **`klDiv` Bracket Soundness (`ratKlIntervalSound`):**
under `AbsCont (ratToRealDist p) (ratToRealDist q)`, `ratKlInterval n p q` brackets
`Dao.Analysis.Probability.Divergences.klDiv (ratToRealDist p) (ratToRealDist q)`. -/
theorem ratKlIntervalSound {α : Type*} [Fintype α] (n : ℕ) (p q : RatFinDist α)
    (hAc : AbsCont (ratToRealDist p) (ratToRealDist q)) :
    (ratKlInterval n p q).mem (klDiv (ratToRealDist p) (ratToRealDist q)) := by
  dsimp only [ratKlInterval, klDiv, klDivFinset]
  refine intervalFinsetSumSound Finset.univ
    (fun a => ratKlTermInterval n (p.w a) (q.w a))
    (fun a => (ratToRealDist p).w a * (Real.log ((ratToRealDist p).w a) - Real.log ((ratToRealDist q).w a)))
    fun a _ => ?_
  dsimp only [ratKlTermInterval, ratToRealDist]
  by_cases hp : 0 < p.w a
  · have hpR : (p.w a : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hp.ne'
    have hqNe : q.w a ≠ 0 := by
      intro hq0
      have hqR : (q.w a : ℝ) = 0 := by rw [hq0, Rat.cast_zero]
      exact hpR (hAc a hqR)
    have hq : 0 < q.w a := lt_of_le_of_ne (q.nonneg a) hqNe.symm
    rw [dif_pos hp, dif_pos hq]
    exact intervalMulSound (intervalConst (p.w a))
      (intervalSub (ratLogPt (p.w a) hp n) (ratLogPt (q.w a) hq n))
      (intervalConstMem (p.w a))
      (intervalSubSound (ratLogPt (p.w a) hp n) (ratLogPt (q.w a) hq n)
        (ratLogPtSound (p.w a) hp n) (ratLogPtSound (q.w a) hq n))
  · have hpEq : p.w a = 0 := le_antisymm (not_lt.mp hp) (p.nonneg a)
    rw [dif_neg hp, hpEq, Rat.cast_zero, zero_mul]
    simpa using intervalConstMem (0 : ℚ)

end Dao.Analysis.Probability.RationalInterval
