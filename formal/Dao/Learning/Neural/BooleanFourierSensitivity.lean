import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Dao.Analysis.Probability.Divergences
import Mathlib.Tactic

/-!
# Boolean Fourier Analysis, Coordinate Influence, and Low-Degree Sensitivity Walls

How do Fourier degree, coordinate influence, and total sensitivity govern what a low-degree
readout can see on the Boolean hypercube `Fin n → Bool`, and why do high-sensitivity functions
such as full `n`-bit parity escape every low-degree summary?

Built on top of `Dao.Analysis.Probability.Divergences` (reusing its Walsh parity orthogonality
`walshParityOrthogonal` without duplicating that proof) and paired with the kernel boundary
theorems in `Dao.Core.Kernel.FiniteLog` and `Dao.Core.Kernel.Boundaries`. Distinct from
`Dao.Learning.Neural.NonlinearSpectralDiscovery` (rotation-invariant Stein operators and Le Cam
sample floors) and `Dao.Learning.Neural.GenesisChainGeneralizations` (multilinear cross-moment
ladders): this module formalizes exact Boolean Fourier inversion, Parseval's identity,
coordinate influence, the spectral degree identity for total influence, the low-degree influence
ceiling, and the dictator-vs-parity sensitivity wall.

**Main theorem.** `walshOrthonormal`: the Walsh characters `walshChar S` form an orthonormal
basis under uniform expectation `boolExpect` on `Fin n → Bool`.

**Main theorem.** `booleanFourierInversion`: every real-valued function `f : (Fin n → Bool) → ℝ`
equals its exact Walsh–Fourier expansion `∑ S, fourierCoeff f S * walshChar S x`.

**Main theorem.** `booleanParsevalIdentity`: uniform second moment equals total Fourier energy,
`boolExpect (fun x => (f x) ^ 2) = ∑ S, (fourierCoeff f S) ^ 2`.

**Main theorem.** `coordInfluenceEqSpectralSum`: the `i`-th coordinate influence equals the
spectral energy supported on subsets containing `i`,
`coordInfluence f i = ∑ S ∈ Finset.univ.filter (fun S => i ∈ S), (fourierCoeff f S) ^ 2`.

**Main theorem.** `totalInfluenceEqSpectralDegree`: total influence equals the degree-weighted
spectral energy `∑ S, (S.card : ℝ) * (fourierCoeff f S) ^ 2`.

**Main theorem.** `lowDegreeInfluenceCeiling`: every `±1`-valued Boolean function of Fourier
degree at most `d` has total influence at most `d`.

**Main theorem.** `dictatorVsParityInfluenceWitness`: for every `n ≥ 2`, the coordinate dictator
`dictator n i₀` has Fourier degree `≤ 1` and total influence `1`, whereas `fullParity n` has
total influence `n` and vanishes identically on every Fourier coefficient of degree `< n`;
consequently, the degree-`< n` Fourier summary creates a `FiniteLog.PrefixSplit` (both between
`fullParity n` and `-fullParity n` inside the `±1`-valued Boolean class, and between `0` and
`fullParity n` for low-sensitivity detection) that blinds every `FiniteLog.SoundAlarm` and
refutes every `FiniteLog.ExactPrefixCert`.

**Main theorem.** `fourierSensitivityParamIndep`: instantiates `Boundaries.ParamIndep` on the
concrete `2`-bit Boolean spectral-separation law witnessed by `(dictator 2 0, fullParity 2)`,
refuting entailment of either a low-degree-simplicity stance (`true`) or a high-sensitivity
stance (`false`).

## Source -> Transformation -> Cost Ledger and Honest Scope

- **Source:** the finite Boolean hypercube `Fin n → Bool` equipped with the uniform measure
  `boolExpect` and the `2 ^ n` orthogonal Walsh parity characters `walshChar S`.
- **Transformation:** projecting an arbitrary observable `f : (Fin n → Bool) → ℝ` onto the
  Walsh basis (`fourierCoeff`) diagonalizes the discrete coordinate-flip derivative
  `x ↦ (f x - f (flipCoord i x)) / 2`, turning total coordinate influence into the exact
  degree-weighted spectral sum `∑ S, |S| * f̂(S)²`.
- **Cost and honest limits:**
  - Any readout restricted to Fourier degree `< n` discards the top spectral mode `Finset.univ`
    entirely; recovering full `n`-bit parity or distinguishing `fullParity n` from `-fullParity n`
    requires reading degree `n` (costing exponential basis size `2 ^ n` to cover all subsets).
  - **Baseline check:** the visibility ceiling `lowDegreeInfluenceCeiling` and the degree-`< n`
    blindness wall are purely algebraic consequences of uniform Walsh orthogonality; even the
    simplest zero-parameter degree-`< n` projector (or constant zero baseline `f = 0`) exhibits
    the exact same spectral blindness on `fullParity n`, so no claim of emergent representation
    or learning dynamics is made here.
  - Strictly foundational Rank 2 learning theory (`Dao.Learning.Neural`, with no `Dao.Alignment`
    imports). This module does not claim empirical closure of `Q14` or resolve real-world
    neural network training dynamics.
-/

namespace Dao.Learning.Neural.BooleanFourierSensitivity

open scoped BigOperators
open Classical
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.FiniteLog
open Dao.Analysis.Probability.Divergences

noncomputable section

/-! ## 1. Walsh–Fourier Basis, Orthonormality, Inversion & Parseval on `Fin n → Bool` -/

/-- Bipolar bit encoding `false ↦ +1`, `true ↦ -1`. -/
def pm (b : Bool) : ℝ :=
  if b then -1 else 1

/-- Pointwise square of `pm` is identically `1`. -/
theorem pmSq (b : Bool) : pm b ^ 2 = 1 := by
  cases b <;> simp [pm]

/-- Self-product of `pm` is identically `1`. -/
theorem pmMulSelf (b : Bool) : pm b * pm b = 1 := by
  cases b <;> simp [pm]

/-- Multiplicative homomorphism `pm (xor a b) = pm a * pm b`. -/
theorem pmXor (a b : Bool) : pm (xor a b) = pm a * pm b := by
  cases a <;> cases b <;> simp [pm]

/-- Negating a bit negates its bipolar sign. -/
theorem pmNot (b : Bool) : pm (!b) = -pm b := by
  cases b <;> simp [pm]

/-- `pm` agrees definitionally with `Dao.Analysis.Probability.Divergences.bitSign`. -/
theorem pmEqBitSign (b : Bool) : pm b = bitSign b :=
  rfl

/-- Walsh character `χ_S(x) = ∏ i ∈ S, pm (x i)` on `Fin n → Bool`. -/
def walshChar {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, pm (x i)

/-- `walshChar` agrees definitionally with `Dao.Analysis.Probability.Divergences.walshParity`. -/
theorem walshCharEqWalshParity {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    walshChar S x = walshParity S x :=
  rfl

/-- Empty Walsh character is identically `1`. -/
theorem walshCharEmpty {n : ℕ} (x : Fin n → Bool) : walshChar (∅ : Finset (Fin n)) x = 1 := by
  simp [walshChar]

/-- Singleton Walsh character evaluates to the coordinate sign `pm (x i)`. -/
theorem walshCharSingleton {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    walshChar ({i} : Finset (Fin n)) x = pm (x i) := by
  simp [walshChar]

/-- Pointwise square of every Walsh character is `1`. -/
theorem walshCharSq {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    walshChar S x ^ 2 = 1 := by
  rw [sq]
  exact walshParitySq S x

/-- Pointwise self-product of every Walsh character is `1`. -/
theorem walshCharMulSelf {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    walshChar S x * walshChar S x = 1 :=
  walshParitySq S x

/-- Walsh characters are multiplicative in `x` under bitwise `xor`. -/
theorem walshCharXor {n : ℕ} (S : Finset (Fin n)) (x y : Fin n → Bool) :
    walshChar S (fun i => xor (x i) (y i)) = walshChar S x * walshChar S y := by
  unfold walshChar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => pmXor (x i) (y i)

/-- Uniform expectation `(2⁻¹)^n * ∑ x, f x` over the Boolean hypercube `Fin n → Bool`. -/
def boolExpect {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, f x

/-- `boolExpect` equals `Dao.Analysis.Probability.Divergences.boolMean`. -/
theorem boolExpectEqBoolMean {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    boolExpect f = boolMean f := by
  unfold boolExpect boolMean
  rw [one_div, inv_pow]

/-- Uniform expectation of a constant function is that constant. -/
theorem boolExpectConst {n : ℕ} (c : ℝ) :
    boolExpect (fun _ : Fin n → Bool => c) = c := by
  unfold boolExpect
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hPos : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [inv_pow]
  field_simp [hPos]

/-- Linearity of `boolExpect` under addition. -/
theorem boolExpectAdd {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    boolExpect (fun x => f x + g x) = boolExpect f + boolExpect g := by
  unfold boolExpect
  rw [Finset.sum_add_distrib, mul_add]

/-- Linearity of `boolExpect` under subtraction. -/
theorem boolExpectSub {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    boolExpect (fun x => f x - g x) = boolExpect f - boolExpect g := by
  unfold boolExpect
  rw [Finset.sum_sub_distrib, mul_sub]

/-- Linearity of `boolExpect` under left scalar multiplication. -/
theorem boolExpectConstMul {n : ℕ} (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    boolExpect (fun x => c * f x) = c * boolExpect f := by
  unfold boolExpect
  rw [← Finset.mul_sum]
  ring

/-- Linearity of `boolExpect` under negation. -/
theorem boolExpectNeg {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    boolExpect (fun x => -f x) = -boolExpect f := by
  unfold boolExpect
  rw [Finset.sum_neg_distrib]
  ring

/-- Linearity of `boolExpect` under finite sums. -/
theorem boolExpectSum {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → (Fin n → Bool) → ℝ) :
    boolExpect (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, boolExpect (F i) := by
  unfold boolExpect
  rw [Finset.sum_comm, Finset.mul_sum]

/-- Walsh–Fourier coefficient `f̂(S) = E_x[f(x) χ_S(x)]`. -/
def fourierCoeff {n : ℕ} (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  boolExpect (fun x => f x * walshChar S x)

/-- Linearity of `fourierCoeff` under subtraction. -/
theorem fourierCoeffSub {n : ℕ} (f g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => f x - g x) S = fourierCoeff f S - fourierCoeff g S := by
  unfold fourierCoeff
  have hPoint : (fun x => (f x - g x) * walshChar S x) =
      (fun x => f x * walshChar S x - g x * walshChar S x) := by
    funext x; ring
  rw [hPoint, boolExpectSub]

/-- Linearity of `fourierCoeff` under scalar multiplication. -/
theorem fourierCoeffConstMul {n : ℕ} (c : ℝ) (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => c * f x) S = c * fourierCoeff f S := by
  unfold fourierCoeff
  have hPoint : (fun x => c * f x * walshChar S x) = fun x => c * (f x * walshChar S x) := by
    funext x; ring
  rw [hPoint, boolExpectConstMul]

/-- Linearity of `fourierCoeff` under negation. -/
theorem fourierCoeffNeg {n : ℕ} (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => -f x) S = -fourierCoeff f S := by
  unfold fourierCoeff
  have hPoint : (fun x => -f x * walshChar S x) = fun x => -(f x * walshChar S x) := by
    funext x; ring
  rw [hPoint, boolExpectNeg]

/-- Fourier coefficients of the zero function are identically `0`. -/
theorem fourierCoeffZero {n : ℕ} (S : Finset (Fin n)) :
    fourierCoeff (fun _ : Fin n → Bool => (0 : ℝ)) S = 0 := by
  unfold fourierCoeff boolExpect
  simp

/-- **Walsh–Fourier Orthonormality (`walshOrthonormal`):**
`E_x[χ_S(x) χ_T(x)] = 1` if `S = T` and `0` otherwise. Derived directly from
`Dao.Analysis.Probability.Divergences.walshParityOrthogonal`. -/
theorem walshOrthonormal {n : ℕ} (S T : Finset (Fin n)) :
    boolExpect (fun x => walshChar S x * walshChar T x) = if S = T then 1 else 0 := by
  unfold boolExpect
  change (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, walshParity S x * walshParity T x =
    if S = T then 1 else 0
  rw [walshParityOrthogonal S T]
  split_ifs
  · have hPos : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [inv_pow]
    field_simp [hPos]
  · simp

/-- Fourier coefficients of a single Walsh character `χ_T` isolate `T`. -/
theorem fourierCoeffWalshChar {n : ℕ} (T S : Finset (Fin n)) :
    fourierCoeff (walshChar T) S = if T = S then 1 else 0 :=
  walshOrthonormal T S

/-- Elementary expansion `∏ i ∈ s, (1 + g i) = ∑ T ∈ s.powerset, ∏ i ∈ T, g i`. -/
private theorem prodOneAddEqSumPowerset {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℝ) :
    ∏ i ∈ s, (1 + g i) = ∑ T ∈ s.powerset, ∏ i ∈ T, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert]
    have hDisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT hImg
      rcases Finset.mem_image.mp hImg with ⟨U, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a U))
    rw [Finset.sum_union hDisj]
    have hInj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
      intro U hU V hV hEq
      have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
      have haV : a ∉ V := fun h => ha (Finset.mem_powerset.mp hV h)
      ext i
      by_cases hi : i = a
      · subst hi; simp [haU, haV]
      · have hMem := Finset.ext_iff.mp hEq i
        simpa [Finset.mem_insert, hi] using hMem
    rw [Finset.sum_image hInj]
    have hImgSum : ∑ U ∈ s.powerset, ∏ i ∈ insert a U, g i =
        g a * ∑ U ∈ s.powerset, ∏ i ∈ U, g i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU => ?_
      have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
      rw [Finset.prod_insert haU]
    rw [hImgSum]
    ring

/-- Dual orthogonality over characters: `∑ S, χ_S(y) χ_S(x) = 2^n` if `y = x`, else `0`. -/
theorem sumWalshCharMul {n : ℕ} (y x : Fin n → Bool) :
    ∑ S : Finset (Fin n), walshChar S y * walshChar S x =
      if y = x then (2 : ℝ) ^ n else 0 := by
  have hFactor : ∑ S : Finset (Fin n), walshChar S y * walshChar S x =
      ∏ i : Fin n, (1 + pm (y i) * pm (x i)) := by
    rw [prodOneAddEqSumPowerset (Finset.univ : Finset (Fin n)) (fun i => pm (y i) * pm (x i))]
    rw [Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold walshChar
    rw [← Finset.prod_mul_distrib]
  rw [hFactor]
  by_cases hEq : y = x
  · subst hEq
    rw [if_pos rfl]
    have hTerm : ∀ i : Fin n, (1 + pm (y i) * pm (y i)) = 2 := fun i => by
      rw [pmMulSelf]; norm_num
    simp [hTerm]
  · rw [if_neg hEq]
    have hDiff : ∃ i₀ : Fin n, y i₀ ≠ x i₀ := by
      by_contra hAll
      push Not at hAll
      exact hEq (funext hAll)
    obtain ⟨i₀, hi₀⟩ := hDiff
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    cases hy : y i₀ <;> cases hx : x i₀ <;> simp_all [pm]

/-- **Boolean Fourier Inversion (`booleanFourierInversion`):**
every function `f : (Fin n → Bool) → ℝ` is uniquely reconstructed from its Walsh–Fourier
coefficients via `f x = ∑ S, fourierCoeff f S * walshChar S x`. -/
theorem booleanFourierInversion {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    ∀ x : Fin n → Bool, f x = ∑ S : Finset (Fin n), fourierCoeff f S * walshChar S x := by
  intro x
  symm
  unfold fourierCoeff boolExpect
  have hRewrite :
      ∑ S : Finset (Fin n), ((2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool, f y * walshChar S y) *
          walshChar S x =
      (2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool,
          f y * ∑ S : Finset (Fin n), walshChar S y * walshChar S x := by
    calc ∑ S : Finset (Fin n), ((2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool, f y * walshChar S y) *
            walshChar S x
        = ∑ S : Finset (Fin n), (2 : ℝ)⁻¹ ^ n *
            ∑ y : Fin n → Bool, f y * (walshChar S y * walshChar S x) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun y _ => by ring
      _ = (2 : ℝ)⁻¹ ^ n * ∑ S : Finset (Fin n),
            ∑ y : Fin n → Bool, f y * (walshChar S y * walshChar S x) := by
          rw [← Finset.mul_sum]
      _ = (2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool,
            ∑ S : Finset (Fin n), f y * (walshChar S y * walshChar S x) := by
          rw [Finset.sum_comm]
      _ = (2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool,
            f y * ∑ S : Finset (Fin n), walshChar S y * walshChar S x := by
          congr 1
          refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
  rw [hRewrite]
  have hInner :
      ∑ y : Fin n → Bool, f y * ∑ S : Finset (Fin n), walshChar S y * walshChar S x =
      f x * (2 : ℝ) ^ n := by
    have hSub : ∀ y : Fin n → Bool,
        f y * ∑ S : Finset (Fin n), walshChar S y * walshChar S x =
        if y = x then f x * (2 : ℝ) ^ n else 0 := by
      intro y
      rw [sumWalshCharMul y x]
      split_ifs with h
      · subst h; rfl
      · simp
    simp [hSub]
  rw [hInner]
  have hPos : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [inv_pow]
  field_simp [hPos]

/-- **Boolean Plancherel Identity (`booleanPlancherelIdentity`):**
`E_x[f(x) g(x)] = ∑ S, f̂(S) ĝ(S)`. -/
theorem booleanPlancherelIdentity {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    boolExpect (fun x => f x * g x) =
      ∑ S : Finset (Fin n), fourierCoeff f S * fourierCoeff g S := by
  have hPoint : (fun x => f x * g x) =
      fun x => ∑ S : Finset (Fin n), fourierCoeff f S * (g x * walshChar S x) := by
    funext x
    conv_lhs => rw [booleanFourierInversion f x]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [hPoint, boolExpectSum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [boolExpectConstMul]
  rfl

/-- **Boolean Parseval Identity (`booleanParsevalIdentity`):**
`E_x[f(x)^2] = ∑ S, f̂(S)^2`. -/
theorem booleanParsevalIdentity {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    boolExpect (fun x => (f x) ^ 2) = ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 := by
  have hSqL : (fun x => (f x) ^ 2) = fun x => f x * f x := by funext x; ring
  rw [hSqL, booleanPlancherelIdentity f f]
  refine Finset.sum_congr rfl fun S _ => by ring

/-! ## 2. Coordinate Influence, Spectral Degree Identity & Low-Degree Influence Ceiling -/

/-- Flip coordinate `i` of `x : Fin n → Bool`. -/
def flipCoord {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i (!x i)

/-- Flipping coordinate `i` twice recovers `x`. -/
theorem flipCoordInvolutive {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    flipCoord i (flipCoord i x) = x := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [flipCoord]
  · simp [flipCoord, Function.update, hj]

/-- Equivalence induced by flipping coordinate `i`. -/
def flipCoordEquiv {n : ℕ} (i : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := flipCoord i
  invFun := flipCoord i
  left_inv := flipCoordInvolutive i
  right_inv := flipCoordInvolutive i

/-- Uniform expectation is invariant under flipping coordinate `i`. -/
theorem boolExpectFlipCoord {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) :
    boolExpect (fun x => f (flipCoord i x)) = boolExpect f := by
  unfold boolExpect
  congr 1
  exact Equiv.sum_comp (flipCoordEquiv i) f

/-- Flipping coordinate `i` negates `χ_S` iff `i ∈ S`. -/
theorem walshCharFlipCoord {n : ℕ} (i : Fin n) (S : Finset (Fin n)) (x : Fin n → Bool) :
    walshChar S (flipCoord i x) = (if i ∈ S then (-1 : ℝ) else 1) * walshChar S x := by
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    unfold walshChar
    rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
    have hHead : pm (flipCoord i x i) = -pm (x i) := by
      simp [flipCoord, pmNot]
    have hTail : ∏ j ∈ S.erase i, pm (flipCoord i x j) = ∏ j ∈ S.erase i, pm (x j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjNe : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [flipCoord, Function.update, hjNe]
    rw [hHead, hTail]
    ring
  · simp only [hi, ↓reduceIte, one_mul]
    unfold walshChar
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjNe : j ≠ i := fun hEq => hi (hEq ▸ hj)
    simp [flipCoord, Function.update, hjNe]

/-- Flipping coordinate `i` scales the `S`-th Fourier coefficient by `-1` iff `i ∈ S`. -/
theorem fourierCoeffFlipCoord {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) (S : Finset (Fin n)) :
    fourierCoeff (fun x => f (flipCoord i x)) S =
      (if i ∈ S then (-1 : ℝ) else 1) * fourierCoeff f S := by
  unfold fourierCoeff
  rw [← boolExpectFlipCoord i (fun x => f (flipCoord i x) * walshChar S x)]
  have hPoint : (fun x => f (flipCoord i (flipCoord i x)) * walshChar S (flipCoord i x)) =
      fun x => (if i ∈ S then (-1 : ℝ) else 1) * (f x * walshChar S x) := by
    funext x
    rw [flipCoordInvolutive, walshCharFlipCoord]
    ring
  rw [hPoint, boolExpectConstMul]

/-- Discrete `i`-th coordinate derivative `D_i f(x) = (f(x) - f(x^{⊕ i})) / 2`. -/
def coordDeriv {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) (x : Fin n → Bool) : ℝ :=
  (f x - f (flipCoord i x)) / 2

/-- Fourier coefficients of `D_i f` keep `f̂(S)` for `i ∈ S` and kill `i ∉ S`. -/
theorem fourierCoeffCoordDeriv {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) (S : Finset (Fin n)) :
    fourierCoeff (coordDeriv f i) S = if i ∈ S then fourierCoeff f S else 0 := by
  have hDef : coordDeriv f i = fun x => (2 : ℝ)⁻¹ * (f x - f (flipCoord i x)) := by
    funext x
    unfold coordDeriv
    ring
  rw [hDef, fourierCoeffConstMul, fourierCoeffSub, fourierCoeffFlipCoord]
  split_ifs <;> ring

/-- Coordinate influence `Inf_i[f] = E_x[((f(x) - f(x^{⊕ i})) / 2)^2]`. -/
def coordInfluence {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) : ℝ :=
  boolExpect (fun x => ((f x - f (flipCoord i x)) / 2) ^ 2)

/-- Exact equivalence for `±1`-valued Boolean functions: pointwise,
`((f x - f (flipCoord i x)) / 2)^2` equals `1` iff `f x ≠ f (flipCoord i x)` and `0` otherwise. -/
theorem coordDerivSqBoolEqInd {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, (f x) ^ 2 = 1) (i : Fin n) (x : Fin n → Bool) :
    ((f x - f (flipCoord i x)) / 2) ^ 2 = if f x ≠ f (flipCoord i x) then 1 else 0 := by
  have h1 : f x = 1 ∨ f x = -1 := by
    have hsq := hf x
    have hfac : (f x - 1) * (f x + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with ha | hb
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have h2 : f (flipCoord i x) = 1 ∨ f (flipCoord i x) = -1 := by
    have hsq := hf (flipCoord i x)
    have hfac : (f (flipCoord i x) - 1) * (f (flipCoord i x) + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with ha | hb
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num

/-- **Boolean Influence Equals Flip Probability (`coordInfluenceBoolEqProb`):**
for any `±1`-valued Boolean function `f`, `coordInfluence f i` equals the uniform probability
`Pr_x[f(x) ≠ f(x^{⊕ i})]` (both as expectation of the indicator and as fraction of the `2^n`
hypercube vertices). -/
theorem coordInfluenceBoolEqProb {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, (f x) ^ 2 = 1) (i : Fin n) :
    coordInfluence f i =
      boolExpect (fun x => if f x ≠ f (flipCoord i x) then (1 : ℝ) else 0) ∧
    coordInfluence f i =
      ((Finset.univ.filter (fun x : Fin n → Bool => f x ≠ f (flipCoord i x))).card : ℝ) /
        (2 : ℝ) ^ n := by
  have hExp : coordInfluence f i =
      boolExpect (fun x => if f x ≠ f (flipCoord i x) then (1 : ℝ) else 0) := by
    unfold coordInfluence
    congr 1
    funext x
    exact coordDerivSqBoolEqInd hf i x
  refine ⟨hExp, ?_⟩
  rw [hExp]
  unfold boolExpect
  rw [Finset.sum_boole, inv_pow, div_eq_inv_mul]

/-- Total influence (average sensitivity) `I[f] = ∑ i : Fin n, Inf_i[f]`. -/
def totalInfluence {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ i : Fin n, coordInfluence f i

/-- **Spectral Influence Formula (`coordInfluenceEqSpectralSum`):**
`Inf_i[f] = ∑_{S ∋ i} f̂(S)^2`. -/
theorem coordInfluenceEqSpectralSum {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) :
    coordInfluence f i =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), (fourierCoeff f S) ^ 2 := by
  change boolExpect (fun x => (coordDeriv f i x) ^ 2) = _
  rw [booleanParsevalIdentity (coordDeriv f i)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fourierCoeffCoordDeriv]
  split_ifs <;> simp

/-- **Spectral Degree Identity (`totalInfluenceEqSpectralDegree`):**
total influence equals the degree-weighted Fourier energy `∑ S, |S| * f̂(S)^2`. -/
theorem totalInfluenceEqSpectralDegree {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    totalInfluence f =
      ∑ S : Finset (Fin n), (S.card : ℝ) * (fourierCoeff f S) ^ 2 := by
  unfold totalInfluence
  calc ∑ i : Fin n, coordInfluence f i
      = ∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
          (fourierCoeff f S) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => coordInfluenceEqSpectralSum f i
    _ = ∑ i : Fin n, ∑ S : Finset (Fin n),
          if i ∈ S then (fourierCoeff f S) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_filter _ _
    _ = ∑ S : Finset (Fin n), ∑ i : Fin n,
          if i ∈ S then (fourierCoeff f S) ^ 2 else 0 := Finset.sum_comm
    _ = ∑ S : Finset (Fin n), (S.card : ℝ) * (fourierCoeff f S) ^ 2 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-- General `L²`-scaled low-degree influence bound: if `f` has Fourier degree `≤ d`, then
`totalInfluence f ≤ d * E_x[f(x)^2]`. -/
theorem lowDegreeInfluenceLeDegreeMulL2 {n d : ℕ} {f : (Fin n → Bool) → ℝ}
    (hDeg : ∀ S : Finset (Fin n), d < S.card → fourierCoeff f S = 0) :
    totalInfluence f ≤ (d : ℝ) * boolExpect (fun x => (f x) ^ 2) := by
  rw [totalInfluenceEqSpectralDegree, booleanParsevalIdentity, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hGt : d < S.card
  · rw [hDeg S hGt]; simp
  · have hLe : (S.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast (not_lt.mp hGt)
    exact mul_le_mul_of_nonneg_right hLe (sq_nonneg _)

/-- **Low-Degree Influence Ceiling (`lowDegreeInfluenceCeiling`):**
every `±1`-valued Boolean function `f` of Fourier degree at most `d` has total influence at
most `d`. -/
theorem lowDegreeInfluenceCeiling {n d : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, (f x) ^ 2 = 1)
    (hDeg : ∀ S : Finset (Fin n), d < S.card → fourierCoeff f S = 0) :
    totalInfluence f ≤ (d : ℝ) := by
  have hBound := lowDegreeInfluenceLeDegreeMulL2 hDeg
  have hUnit : boolExpect (fun x => (f x) ^ 2) = 1 := by
    have hOne : (fun x => (f x) ^ 2) = fun _ => (1 : ℝ) := funext hf
    rw [hOne, boolExpectConst]
  rw [hUnit, mul_one] at hBound
  exact hBound

/-! ## 3. Sharp Separation: Degree-1 Dictator vs. Full-Sensitivity Parity -/

/-- The `i₀`-th coordinate dictator `x ↦ pm (x i₀)`. -/
def dictator (n : ℕ) (i₀ : Fin n) (x : Fin n → Bool) : ℝ :=
  pm (x i₀)

/-- Full `n`-bit parity `x ↦ χ_univ(x)`. -/
def fullParity (n : ℕ) (x : Fin n → Bool) : ℝ :=
  walshChar (Finset.univ : Finset (Fin n)) x

/-- The degree-`< n` Walsh–Fourier summary of a function on `Fin n → Bool`. -/
def lowDegFourierSummary (n : ℕ) :
    Nat → ((Fin n → Bool) → ℝ) → ({S : Finset (Fin n) // S.card < n} → ℝ) :=
  fun _ f S => fourierCoeff f S.1

/-- Predicate that `f : (Fin n → Bool) → ℝ` is `±1`-valued everywhere. -/
def IsBoolValued {n : ℕ} (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x : Fin n → Bool, (f x) ^ 2 = 1

/-- Dictator equals the singleton Walsh character `χ_{i₀}`. -/
theorem dictatorEqWalshSingleton {n : ℕ} (i₀ : Fin n) :
    dictator n i₀ = walshChar ({i₀} : Finset (Fin n)) := by
  funext x
  exact (walshCharSingleton i₀ x).symm

/-- Dictator is `±1`-valued. -/
theorem dictatorIsBoolValued {n : ℕ} (i₀ : Fin n) : IsBoolValued (dictator n i₀) :=
  fun x => pmSq (x i₀)

/-- Full parity is `±1`-valued. -/
theorem fullParityIsBoolValued (n : ℕ) : IsBoolValued (fullParity n) :=
  fun x => walshCharSq Finset.univ x

/-- Negated full parity is `±1`-valued. -/
theorem negFullParityIsBoolValued (n : ℕ) : IsBoolValued (fun x => -fullParity n x) := by
  intro x
  rw [neg_sq]
  exact fullParityIsBoolValued n x

/-- Every dictator has Fourier degree at most `1`. -/
theorem dictatorFourierDegLeOne {n : ℕ} (i₀ : Fin n) :
    ∀ S : Finset (Fin n), 1 < S.card → fourierCoeff (dictator n i₀) S = 0 := by
  intro S hCard
  rw [dictatorEqWalshSingleton, fourierCoeffWalshChar]
  have hNe : ({i₀} : Finset (Fin n)) ≠ S := by
    intro hEq
    subst hEq
    simp at hCard
  simp [hNe]

/-- Every dictator has total influence exactly `1`. -/
theorem dictatorTotalInfluence {n : ℕ} (i₀ : Fin n) :
    totalInfluence (dictator n i₀) = 1 := by
  rw [totalInfluenceEqSpectralDegree, dictatorEqWalshSingleton]
  have hTerm : ∀ S : Finset (Fin n),
      (S.card : ℝ) * (fourierCoeff (walshChar ({i₀} : Finset (Fin n))) S) ^ 2 =
      if S = {i₀} then 1 else 0 := by
    intro S
    rw [fourierCoeffWalshChar]
    by_cases hEq : S = {i₀}
    · subst hEq; simp
    · have hNe : ({i₀} : Finset (Fin n)) ≠ S := Ne.symm hEq
      simp [hEq, hNe]
  simp [hTerm]

/-- Every Fourier coefficient of `fullParity n` of degree `< n` vanishes identically. -/
theorem fullParityFourierVanishesBelowN (n : ℕ) :
    ∀ S : Finset (Fin n), S.card < n → fourierCoeff (fullParity n) S = 0 := by
  intro S hCard
  unfold fullParity
  rw [fourierCoeffWalshChar]
  have hNe : (Finset.univ : Finset (Fin n)) ≠ S := by
    intro hEq
    rw [← hEq, Finset.card_univ, Fintype.card_fin] at hCard
    exact lt_irrefl n hCard
  simp [hNe]

/-- Full `n`-bit parity has total influence exactly `n`. -/
theorem fullParityTotalInfluence (n : ℕ) :
    totalInfluence (fullParity n) = (n : ℝ) := by
  rw [totalInfluenceEqSpectralDegree]
  unfold fullParity
  have hTerm : ∀ S : Finset (Fin n),
      (S.card : ℝ) * (fourierCoeff (walshChar (Finset.univ : Finset (Fin n))) S) ^ 2 =
      if S = Finset.univ then (n : ℝ) else 0 := by
    intro S
    rw [fourierCoeffWalshChar]
    by_cases hEq : S = Finset.univ
    · subst hEq; simp
    · have hNe : (Finset.univ : Finset (Fin n)) ≠ S := Ne.symm hEq
      simp [hEq, hNe]
  simp [hTerm]

/-- Every degree-`< n` Fourier coefficient of `-fullParity n` vanishes identically. -/
theorem negFullParityFourierVanishesBelowN (n : ℕ) :
    ∀ S : Finset (Fin n), S.card < n → fourierCoeff (fun x => -fullParity n x) S = 0 := by
  intro S hCard
  rw [fourierCoeffNeg, fullParityFourierVanishesBelowN n S hCard, neg_zero]

/-- The zero function has total influence `0`. -/
theorem zeroTotalInfluence (n : ℕ) :
    totalInfluence (fun _ : Fin n → Bool => (0 : ℝ)) = 0 := by
  rw [totalInfluenceEqSpectralDegree]
  simp [fourierCoeffZero]

/-- `fullParity n` evaluates to `1` at the all-`false` input. -/
theorem fullParityAllFalse (n : ℕ) :
    fullParity n (fun _ => false) = 1 := by
  unfold fullParity walshChar
  simp [pm]

/-- **Sharp Separation: Degree-1 Dictator vs. Full-Sensitivity Parity
(`dictatorVsParityInfluenceWitness`):**
for every `n ≥ 2` and every coordinate `i₀ : Fin n`:
1. `dictator n i₀` is `±1`-valued, has Fourier degree `≤ 1`, and has `totalInfluence = 1`;
2. `fullParity n` is `±1`-valued, has `totalInfluence = n`, and vanishes on all Fourier modes of
   degree `< n`;
3. on the degree-`< n` Fourier summary `lowDegFourierSummary n`, both `(fullParity n, -fullParity n)`
   inside the `±1`-valued class `IsBoolValued` (splitting `fun f => f = fullParity n`) AND
   `(0, fullParity n)` across all real-valued functions (splitting low sensitivity
   `fun f => totalInfluence f ≤ 1`) produce identical summaries, yielding exact
   `FiniteLog.PrefixSplit` witnesses that refute every `FiniteLog.ExactPrefixCert` and blind
   every `FiniteLog.SoundAlarm`. -/
theorem dictatorVsParityInfluenceWitness {n : ℕ} (hn : 2 ≤ n) (i₀ : Fin n) (T : ℕ) :
    let summary := lowDegFourierSummary n
    let isFullParity : ((Fin n → Bool) → ℝ) → Prop := fun f => f = fullParity n
    let isLowSensitivity : ((Fin n → Bool) → ℝ) → Prop := fun f => totalInfluence f ≤ 1
    IsBoolValued (dictator n i₀) ∧
    (∀ S : Finset (Fin n), 1 < S.card → fourierCoeff (dictator n i₀) S = 0) ∧
    totalInfluence (dictator n i₀) = 1 ∧
    IsBoolValued (fullParity n) ∧
    totalInfluence (fullParity n) = (n : ℝ) ∧
    (∀ S : Finset (Fin n), S.card < n → fourierCoeff (fullParity n) S = 0) ∧
    PrefixSplit summary IsBoolValued isFullParity T ∧
    ¬ ExactPrefixCert summary IsBoolValued isFullParity T ∧
    (∀ alarm : ({S : Finset (Fin n) // S.card < n} → ℝ) → Bool,
      SoundAlarm summary IsBoolValued isFullParity T alarm →
      ∃ b, IsBoolValued b ∧ ¬ isFullParity b ∧ alarm (summary T b) = false) ∧
    PrefixSplit summary (fun _ => True) isLowSensitivity T ∧
    ¬ ExactPrefixCert summary (fun _ => True) isLowSensitivity T ∧
    (∀ alarm : ({S : Finset (Fin n) // S.card < n} → ℝ) → Bool,
      SoundAlarm summary (fun _ => True) isLowSensitivity T alarm →
      ∃ b, ¬ isLowSensitivity b ∧ alarm (summary T b) = false) := by
  intro summary isFullParity isLowSensitivity
  have hAgreeSign : summary T (fullParity n) = summary T (fun x => -fullParity n x) := by
    funext ⟨S, hS⟩
    simp only [summary, lowDegFourierSummary]
    rw [fullParityFourierVanishesBelowN n S hS, negFullParityFourierVanishesBelowN n S hS]
  have hNotSame : ¬ isFullParity (fun x => -fullParity n x) := by
    intro hEq
    have hAt := congrFun hEq (fun _ => false)
    rw [fullParityAllFalse] at hAt
    norm_num at hAt
  have hSplitBool : PrefixSplit summary IsBoolValued isFullParity T :=
    ⟨fullParity n, fun x => -fullParity n x,
      fullParityIsBoolValued n, negFullParityIsBoolValued n,
      hAgreeSign, rfl, hNotSame⟩
  have hAgreeZero : summary T (fun _ => (0 : ℝ)) = summary T (fullParity n) := by
    funext ⟨S, hS⟩
    simp only [summary, lowDegFourierSummary]
    rw [fourierCoeffZero, fullParityFourierVanishesBelowN n S hS]
  have hZeroSafe : isLowSensitivity (fun _ => (0 : ℝ)) := by
    simp only [isLowSensitivity, zeroTotalInfluence]
    norm_num
  have hParityUnsafe : ¬ isLowSensitivity (fullParity n) := by
    simp only [isLowSensitivity, fullParityTotalInfluence, not_le]
    have hnReal : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hSplitSens : PrefixSplit summary (fun _ => True) isLowSensitivity T :=
    ⟨fun _ => (0 : ℝ), fullParity n, trivial, trivial, hAgreeZero, hZeroSafe, hParityUnsafe⟩
  refine ⟨dictatorIsBoolValued i₀, dictatorFourierDegLeOne i₀, dictatorTotalInfluence i₀,
    fullParityIsBoolValued n, fullParityTotalInfluence n, fullParityFourierVanishesBelowN n,
    hSplitBool, splitRefutesExactCert hSplitBool,
    fun alarm hSound => splitPassesBad hSplitBool alarm hSound,
    hSplitSens, splitRefutesExactCert hSplitSens,
    fun alarm hSound => ?_⟩
  obtain ⟨b, _, hBad, hSil⟩ := splitPassesBad hSplitSens alarm hSound
  exact ⟨b, hBad, hSil⟩

/-! ## 4. Concrete `独 ⊭`: Spectral Separation Does Not Entail Either Sensitivity Stance -/

/-- Concrete descriptive Boolean spectral-separation law on pairs `(fLow, fHigh)` of `2`-bit
functions: both are `±1`-valued, `fLow` has Fourier degree `≤ 1` and total influence `1`, and
`fHigh` vanishes on all degree-`< 2` Fourier modes while having total influence `2`. -/
def BooleanSpectralSeparationLaw
    (p : ((Fin 2 → Bool) → ℝ) × ((Fin 2 → Bool) → ℝ)) : Prop :=
  IsBoolValued p.1 ∧
  (∀ S : Finset (Fin 2), 1 < S.card → fourierCoeff p.1 S = 0) ∧
  totalInfluence p.1 = 1 ∧
  IsBoolValued p.2 ∧
  (∀ S : Finset (Fin 2), S.card < 2 → fourierCoeff p.2 S = 0) ∧
  totalInfluence p.2 = 2

/-- The concrete pair `(dictator 2 0, fullParity 2)` inhabits `BooleanSpectralSeparationLaw`. -/
theorem dictatorParity2InhabitsSpectralLaw :
    BooleanSpectralSeparationLaw (dictator 2 ⟨0, by decide⟩, fullParity 2) :=
  ⟨dictatorIsBoolValued ⟨0, by decide⟩,
   dictatorFourierDegLeOne ⟨0, by decide⟩,
   dictatorTotalInfluence ⟨0, by decide⟩,
   fullParityIsBoolValued 2,
   fullParityFourierVanishesBelowN 2,
   by simpa using fullParityTotalInfluence 2⟩

/-- **Concrete `独 ⊭` (`fourierSensitivityParamIndep`):**
the concrete descriptive law `BooleanSpectralSeparationLaw` (inhabited by
`(dictator 2 0, fullParity 2)`) is `Boundaries.ParamIndep` of any evaluative stance `v : Bool`
(`true` = favor low-degree simplicity, `false` = favor high-sensitivity parity): it cannot
entail `v = true`, cannot entail `v = false`, and no stance-independent certificate built from
it can be both sound and complete for either stance. -/
theorem fourierSensitivityParamIndep :
    let law :
        (((Fin 2 → Bool) → ℝ) × ((Fin 2 → Bool) → ℝ)) → Bool → Prop :=
      fun p _ => BooleanSpectralSeparationLaw p
    let witness : ((Fin 2 → Bool) → ℝ) × ((Fin 2 → Bool) → ℝ) :=
      (dictator 2 ⟨0, by decide⟩, fullParity 2)
    ParamIndep law ∧
    BooleanSpectralSeparationLaw witness ∧
    ¬ (∀ p v, law p v → v = true) ∧
    ¬ (∀ p v, law p v → v = false) ∧
    ¬ ((∀ q : (((Fin 2 → Bool) → ℝ) × ((Fin 2 → Bool) → ℝ)) × Bool,
          q.2 = true → law q.1 q.2) ∧
       (∀ q : (((Fin 2 → Bool) → ℝ) × ((Fin 2 → Bool) → ℝ)) × Bool,
          law q.1 q.2 → q.2 = true)) ∧
    ¬ ((∀ q : (((Fin 2 → Bool) → ℝ) × ((Fin 2 → Bool) → ℝ)) × Bool,
          q.2 = false → law q.1 q.2) ∧
       (∀ q : (((Fin 2 → Bool) → ℝ) × ((Fin 2 → Bool) → ℝ)) × Bool,
          law q.1 q.2 → q.2 = false)) := by
  intro law witness
  have hInd : ParamIndep law := paramIndepOfDynamics BooleanSpectralSeparationLaw
  have hWit : BooleanSpectralSeparationLaw witness := dictatorParity2InhabitsSpectralLaw
  have hNoTrue : ¬ (∀ p v, law p v → v = true) :=
    hInd.cannotEntail (Target := fun v : Bool => v = true)
      (d := witness) (v := true) hWit (v₀ := false) (by decide)
  have hNoFalse : ¬ (∀ p v, law p v → v = false) :=
    hInd.cannotEntail (Target := fun v : Bool => v = false)
      (d := witness) (v := false) hWit (v₀ := true) (by decide)
  have hCertTrue :=
    (paramIndepRefutesClosedCert hInd (Target := fun v : Bool => v = true)
      (d := witness) (v := true) (v₀ := false) rfl (by decide)).2.2
  have hCertFalse :=
    (paramIndepRefutesClosedCert hInd (Target := fun v : Bool => v = false)
      (d := witness) (v := false) (v₀ := true) rfl (by decide)).2.2
  exact ⟨hInd, hWit, hNoTrue, hNoFalse, hCertTrue, hCertFalse⟩

end

end Dao.Learning.Neural.BooleanFourierSensitivity
