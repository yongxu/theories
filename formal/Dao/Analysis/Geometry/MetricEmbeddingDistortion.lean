import Dao.Analysis.Geometry.EuclideanProjection
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Observation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Metric Embedding Distortion Walls and Binary Hamming Sphere-Packing Capacity

**Main theorem.** `c4EuclideanDistortionLowerBound`: for every Euclidean dimension `d` and every
non-expanding map `f : Fin 4 → (Fin d → ℝ)` from the 4-cycle graph metric `c4Dist`, at least one
opposite pair contracts squared distance to at most `2`, forcing `Real.sqrt 2 * eucNorm (f u - f v) ≤ c4Dist u v`
for some distinct pair `u ≠ v` (bi-Lipschitz distortion at least `√2` in every dimension `d`,
matched sharply by `c4SquareEmbed` in `c4EuclideanDistortionSharp` while `c4L1IsometricEmbedding`
embeds `c4Dist` isometrically into `(Fin 2 → ℝ)` under `l1Dist`).

**Main theorem.** `clawOneDimDistortionWall`: every non-expanding 1D embedding `f : Fin 4 → ℝ` of
the claw metric `clawDist` on `K_{1,3}` places two distinct leaves on the same side of `f 0`,
forcing leaf-pair contraction `2 * |f i - f j| ≤ clawDist i j`; the sharpened theorem
`clawOneDimExactDistortionWall` pushes the exact 1D bi-Lipschitz floor to `3` (attained sharply by
`clawLineEmbed` in `clawOneDimDistortionSharp`), contrasted with the isometric `ℓ₁³` embedding
`clawL1IsometricEmbedding`.

**Main theorem.** `hammingSpherePackingBound`: any binary codebook `C : Finset (Fin n → Bool)` with
pairwise minimum Hamming distance at least `2 * t + 1` has pairwise disjoint radius-`t` Hamming
balls of uniform size `(hammingBall (fun _ : Fin n => false) t).card`, forcing
`C.card * (hammingBall (fun _ : Fin n => false) t).card ≤ 2 ^ n`; conversely,
`hammingCodeCapacityCollisionPrefixSplit` shows that whenever `2 ^ n < C.card * ballCard`, a
radius-`t` ball collision yields a `FiniteLog.PrefixSplit` and `Observation.FiberSplit` for
`t`-error received-word decoding, instantiated sharply at `n = 3, t = 1` in
`hamming3SpherePackingWitness` and `hamming3OverCapacityPrefixSplit`.

## Original Question

What exact metric distortion bounds obstruct embedding finite graph metrics (`C₄` and `K_{1,3}`)
into Euclidean spaces of arbitrary dimension or 1D lines, and what exact sphere-packing capacity
ceiling limits error-correcting codes on the binary hypercube `{0, 1}ⁿ`?

## Source -> Transformation -> Cost Ledger

- **Source (explicit premises)**:
  1. Finite graph shortest-path metrics `c4Dist` (`C₄`) and `clawDist` (`K_{1,3}`) on `Fin 4`,
     paired with non-expanding (or bi-Lipschitz) maps into Euclidean `(Fin d → ℝ, eucNorm)` or 1D
     `(ℝ, |·|)`.
  2. The binary Hamming space `(Fin n → Bool, hammingDist)` with codebook `C : Finset (Fin n → Bool)`
     and error radius `t : ℕ`, observed through the received word `receivedObs` under
     `AdmittedChannel C t`.
- **Transformation (mechanism)**:
  1. On `C₄`, the exact coordinatewise algebraic identity `euclideanFourPointIdentity` yields the
     dimension-independent Enflo / short-diagonal inequality `euclideanFourPointEnflo`
     (`‖a - c‖² + ‖b - e‖² ≤ ‖a - b‖² + ‖b - c‖² + ‖c - e‖² + ‖e - a‖²`), turning the four unit
     edges into a sum-of-diagonals cap of `4` and forcing at least one opposite pair of graph
     distance `2` to satisfy `eucSqNorm ≤ 2`.
  2. On `K_{1,3}`, total order on `ℝ` forces two of the three leaves onto the same side of `f 0`;
     their difference is bounded by `1` (giving leaf contraction factor `2`), and requiring all
     pairwise contractions to beat factor `3` contradicts the interval sum `> 1/3 + 2/3 = 1`.
  3. On `Fin n → Bool`, bitwise XOR translation (`hammingBallCard_eq`) gives every radius-`t` ball
     the same cardinality; the triangle inequality `hammingDist_triangle` makes balls around
     codewords at distance `≥ 2 * t + 1` pairwise disjoint, bounding `C.card * ballCard ≤ 2 ^ n`,
     while exceeding `2 ^ n` forces a shared received word `z` inside two distinct balls, producing
     an exact `FiniteLog.PrefixSplit` and refuting `FiniteLog.ExactPrefixCert`.
- **Cost and baseline contrast**:
  1. `c4EuclideanDistortionLowerBound` is a purely Euclidean inner-product wall (independent of `d`),
     not a low-dimension artifact: the exact same map `c4SquareEmbed : Fin 4 → (Fin 2 → ℝ)`
     attains distortion `√2` in `ℓ₂²` and exact distortion `1` (isometry) in `ℓ₁²`
     (`c4L1IsometricEmbedding`).
  2. `clawOneDimExactDistortionWall` is a 1D linear-order wall (exact distortion `3`, attained by
     `clawLineEmbed`): lifting to `ℓ₁³` drops distortion to `1` (`clawL1IsometricEmbedding`).
  3. At `n = 3, t = 1`, the ball size is `4` and ambient size is `8`, so `repCode3` (`card = 2`)
     saturates packing tightly and admits an exact majority decoder
     (`hamming3RepCodeExactPrefixCert`), whereas ANY `3`-codeword codebook triggers a radius-`1`
     collision and `FiniteLog.PrefixSplit` (`hamming3OverCapacityPrefixSplit`).

## Honest Scope

- **Assumes.** Finite graph metrics on `Fin 4`, finite-dimensional Euclidean inner-product spaces
  `Fin d → ℝ` (reusing `Dao.Analysis.Geometry.EuclideanProjection`), real 1D order geometry, and
  finite binary Hamming spaces `Fin n → Bool`.
- **Does not show.** Bourgain's `O(log n)` general finite-metric embedding theorem, asymptotic
  Gilbert-Varshamov / Plotkin / Elias-Bassalygo coding bounds, or infinite-dimensional Hilbert
  space embeddings beyond finite `d`.
-/

namespace Dao.Analysis.Geometry.MetricEmbeddingDistortion

open scoped BigOperators
open Dao.Analysis.Geometry.EuclideanProjection
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Observation

/-! ## 1. 4-Cycle `C₄` Metric, Enflo Inequality, and Euclidean `√2` Distortion Wall -/

/-- Shortest-path graph metric on the 4-cycle `0 - 1 - 2 - 3 - 0`:
`0` on the diagonal, `2` on opposite pairs `(0, 2)` and `(1, 3)`, and `1` on adjacent pairs. -/
def c4Dist (u v : Fin 4) : ℝ :=
  if u = v then 0
  else if (u.val + 2) % 4 = v.val then 2
  else 1

theorem c4DistSelf (u : Fin 4) : c4Dist u u = 0 := by
  simp [c4Dist]

theorem c4DistNonneg (u v : Fin 4) : 0 ≤ c4Dist u v := by
  fin_cases u <;> fin_cases v <;> norm_num [c4Dist]

theorem c4DistSymm (u v : Fin 4) : c4Dist u v = c4Dist v u := by
  fin_cases u <;> fin_cases v <;> norm_num [c4Dist]

theorem c4DistEqZeroIff (u v : Fin 4) : c4Dist u v = 0 ↔ u = v := by
  fin_cases u <;> fin_cases v <;> norm_num [c4Dist]

theorem c4DistTriangle (u v w : Fin 4) : c4Dist u w ≤ c4Dist u v + c4Dist v w := by
  fin_cases u <;> fin_cases v <;> fin_cases w <;> norm_num [c4Dist]

/-- Exact 4-point Euclidean algebraic identity in any dimension `d`:
the excess of the four cyclic edge squares over the two diagonal squares equals the squared norm
of the alternating vector sum `a - b + c - e`. -/
theorem euclideanFourPointIdentity {d : ℕ} (a b c e : Fin d → ℝ) :
    eucSqNorm (a - b) + eucSqNorm (b - c) + eucSqNorm (c - e) + eucSqNorm (e - a)
      - (eucSqNorm (a - c) + eucSqNorm (b - e)) =
      eucSqNorm (a - b + c - e) := by
  unfold eucSqNorm eucDot
  simp only [Pi.sub_apply, Pi.add_apply]
  have hL :
      (∑ i : Fin d, (a i - b i) * (a i - b i)) +
      (∑ i : Fin d, (b i - c i) * (b i - c i)) +
      (∑ i : Fin d, (c i - e i) * (c i - e i)) +
      (∑ i : Fin d, (e i - a i) * (e i - a i)) -
      ((∑ i : Fin d, (a i - c i) * (a i - c i)) +
       (∑ i : Fin d, (b i - e i) * (b i - e i))) =
      ∑ i : Fin d,
        ((a i - b i) * (a i - b i) + (b i - c i) * (b i - c i) +
         (c i - e i) * (c i - e i) + (e i - a i) * (e i - a i) -
         ((a i - c i) * (a i - c i) + (b i - e i) * (b i - e i))) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hL]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Exact Euclidean 4-point Enflo / short-diagonal inequality in any dimension `d`:
the sum of squared diagonal lengths never exceeds the sum of the four squared cyclic side lengths. -/
theorem euclideanFourPointEnflo {d : ℕ} (a b c e : Fin d → ℝ) :
    eucSqNorm (a - c) + eucSqNorm (b - e) ≤
      eucSqNorm (a - b) + eucSqNorm (b - c) + eucSqNorm (c - e) + eucSqNorm (e - a) := by
  have hId := euclideanFourPointIdentity a b c e
  have hNonneg := eucSqNormNonneg (a - b + c - e)
  linarith

/-- Helper: squaring a nonnegative Euclidean norm upper bound yields a squared-norm bound. -/
private theorem eucSqNormLeOfEucNormLe {d : ℕ} {x : Fin d → ℝ} {r : ℝ}
    (hNorm : eucNorm x ≤ r) : eucSqNorm x ≤ r ^ 2 := by
  have hNonneg : 0 ≤ eucNorm x := eucNormNonneg x
  rw [← eucNormSq x]
  nlinarith

/-- Helper: converting `eucSqNorm x ≤ 2` into `√2 * eucNorm x ≤ 2`. -/
private theorem sqrtTwoMulEucNormLeTwo {d : ℕ} {x : Fin d → ℝ}
    (hSq : eucSqNorm x ≤ 2) : Real.sqrt 2 * eucNorm x ≤ 2 := by
  have h1 : eucNorm x ≤ Real.sqrt 2 := by
    rw [eucNorm]
    exact Real.sqrt_le_sqrt hSq
  have h2 : Real.sqrt 2 * eucNorm x ≤ Real.sqrt 2 * Real.sqrt 2 :=
    mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2)
  have h3 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linarith

/-- **Main Euclidean distortion wall on `C₄`**: for ANY dimension `d` and ANY non-expanding map
`f : Fin 4 → (Fin d → ℝ)` (`∀ u v, eucNorm (f u - f v) ≤ c4Dist u v`), at least one opposite pair
satisfies `eucSqNorm ≤ 2`, forcing contraction factor at least `√2` on some distinct pair. -/
theorem c4EuclideanDistortionLowerBound {d : ℕ} (f : Fin 4 → (Fin d → ℝ))
    (hLip : ∀ u v : Fin 4, eucNorm (f u - f v) ≤ c4Dist u v) :
    (eucSqNorm (f 0 - f 2) ≤ 2 ∨ eucSqNorm (f 1 - f 3) ≤ 2) ∧
      ∃ u v : Fin 4, u ≠ v ∧ Real.sqrt 2 * eucNorm (f u - f v) ≤ c4Dist u v := by
  have h01 : eucSqNorm (f 0 - f 1) ≤ 1 := by
    have h := hLip 0 1
    simp [c4Dist] at h
    have hsq := eucSqNormLeOfEucNormLe h
    linarith
  have h12 : eucSqNorm (f 1 - f 2) ≤ 1 := by
    have h := hLip 1 2
    simp [c4Dist] at h
    have hsq := eucSqNormLeOfEucNormLe h
    linarith
  have h23 : eucSqNorm (f 2 - f 3) ≤ 1 := by
    have h := hLip 2 3
    simp [c4Dist] at h
    have hsq := eucSqNormLeOfEucNormLe h
    linarith
  have h30 : eucSqNorm (f 3 - f 0) ≤ 1 := by
    have h := hLip 3 0
    simp [c4Dist] at h
    have hsq := eucSqNormLeOfEucNormLe h
    linarith
  have hEnflo := euclideanFourPointEnflo (f 0) (f 1) (f 2) (f 3)
  have hSum : eucSqNorm (f 0 - f 2) + eucSqNorm (f 1 - f 3) ≤ 4 := by linarith
  have hOr : eucSqNorm (f 0 - f 2) ≤ 2 ∨ eucSqNorm (f 1 - f 3) ≤ 2 := by
    by_contra hBoth
    push Not at hBoth
    linarith
  refine ⟨hOr, ?_⟩
  rcases hOr with h02 | h13
  · refine ⟨0, 2, by decide, ?_⟩
    have hDist : c4Dist 0 2 = 2 := by simp [c4Dist]
    rw [hDist]
    exact sqrtTwoMulEucNormLeTwo h02
  · refine ⟨1, 3, by decide, ?_⟩
    have hDist : c4Dist 1 3 = 2 := by simp [c4Dist]
    rw [hDist]
    exact sqrtTwoMulEucNormLeTwo h13

/-- Scale-invariant bi-Lipschitz formulation of the `C₄` Euclidean distortion wall:
if `c₁ * c4Dist u v ≤ eucNorm (f u - f v) ≤ c₂ * c4Dist u v` for all `u, v : Fin 4` with
`0 < c₁`, then `Real.sqrt 2 * c₁ ≤ c₂` (so the distortion ratio `c₂ / c₁` is at least `√2` in
every Euclidean dimension `d`). -/
theorem c4EuclideanBiLipschitzLowerBound {d : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (f : Fin 4 → (Fin d → ℝ))
    (hBiLip : ∀ u v : Fin 4,
      c₁ * c4Dist u v ≤ eucNorm (f u - f v) ∧ eucNorm (f u - f v) ≤ c₂ * c4Dist u v) :
    Real.sqrt 2 * c₁ ≤ c₂ := by
  have hc₂Pos : 0 < c₂ := by
    have h := hBiLip 0 1
    have hd : c4Dist 0 1 = 1 := by norm_num [c4Dist]
    rw [hd] at h
    linarith
  let g : Fin 4 → (Fin d → ℝ) := fun u => c₂⁻¹ • f u
  have hgLip : ∀ u v : Fin 4, eucNorm (g u - g v) ≤ c4Dist u v := by
    intro u v
    have hEq : g u - g v = c₂⁻¹ • (f u - f v) := by
      ext i
      simp [g, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hEq, eucNormSmul, abs_of_pos (inv_pos.mpr hc₂Pos)]
    have hUp := (hBiLip u v).2
    have hMul := mul_le_mul_of_nonneg_left hUp (le_of_lt (inv_pos.mpr hc₂Pos))
    have hCancel : c₂⁻¹ * (c₂ * c4Dist u v) = c4Dist u v := by
      field_simp [ne_of_gt hc₂Pos]
    linarith
  obtain ⟨_, u, v, huv, hContract⟩ := c4EuclideanDistortionLowerBound g hgLip
  have hDistPos : 0 < c4Dist u v := by
    have hnn := c4DistNonneg u v
    have hne : c4Dist u v ≠ 0 := fun h0 => huv ((c4DistEqZeroIff u v).mp h0)
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  have hEq : g u - g v = c₂⁻¹ • (f u - f v) := by
    ext i
    simp [g, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hEq, eucNormSmul, abs_of_pos (inv_pos.mpr hc₂Pos)] at hContract
  have hLow := (hBiLip u v).1
  have h1 : Real.sqrt 2 * (c₂⁻¹ * (c₁ * c4Dist u v)) ≤ c4Dist u v := by
    have hStep := mul_le_mul_of_nonneg_left hLow (le_of_lt (inv_pos.mpr hc₂Pos))
    have hStep2 := mul_le_mul_of_nonneg_left hStep (Real.sqrt_nonneg 2)
    linarith
  have h2 : Real.sqrt 2 * c₁ * c4Dist u v ≤ c₂ * c4Dist u v := by
    have hMul := mul_le_mul_of_nonneg_left h1 (le_of_lt hc₂Pos)
    have hSimplify : c₂ * (Real.sqrt 2 * (c₂⁻¹ * (c₁ * c4Dist u v))) =
        Real.sqrt 2 * c₁ * c4Dist u v := by
      field_simp [ne_of_gt hc₂Pos]
    linarith
  nlinarith

/-- Explicit `ℓ₁` distance on `Fin d → ℝ`. -/
def l1Dist {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, |x i - y i|

/-- Unit-square embedding of `C₄` into `Fin 2 → ℝ`:
`0 ↦ (0, 0)`, `1 ↦ (1, 0)`, `2 ↦ (1, 1)`, `3 ↦ (0, 1)`. -/
def c4SquareEmbed : Fin 4 → (Fin 2 → ℝ)
  | 0 => ![0, 0]
  | 1 => ![1, 0]
  | 2 => ![1, 1]
  | 3 => ![0, 1]

private theorem c4SquareEucSqNorm (u v : Fin 4) :
    eucSqNorm (c4SquareEmbed u - c4SquareEmbed v) =
      if u = v then 0 else if (u.val + 2) % 4 = v.val then 2 else 1 := by
  fin_cases u <;> fin_cases v <;>
    simp [eucSqNorm, eucDot, c4SquareEmbed, Fin.sum_univ_two] <;> norm_num

/-- **Sharpness of the `C₄` Euclidean `√2` wall**: `c4SquareEmbed : Fin 4 → (Fin 2 → ℝ)` is
non-expanding (`eucNorm ≤ c4Dist`), expands by at most `√2` on every pair
(`c4Dist ≤ √2 * eucNorm`), and attains exact diagonal norm `√2` on both opposite pairs. -/
theorem c4EuclideanDistortionSharp :
    (∀ u v : Fin 4, eucNorm (c4SquareEmbed u - c4SquareEmbed v) ≤ c4Dist u v) ∧
    (∀ u v : Fin 4, c4Dist u v ≤ Real.sqrt 2 * eucNorm (c4SquareEmbed u - c4SquareEmbed v)) ∧
    eucNorm (c4SquareEmbed 0 - c4SquareEmbed 2) = Real.sqrt 2 ∧
    eucNorm (c4SquareEmbed 1 - c4SquareEmbed 3) = Real.sqrt 2 := by
  have hSqrt2Le2 : Real.sqrt 2 ≤ 2 := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h4]
    exact Real.sqrt_le_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v
    rw [eucNorm, c4SquareEucSqNorm]
    fin_cases u <;> fin_cases v <;> simp [c4Dist] <;> linarith
  · intro u v
    rw [eucNorm, c4SquareEucSqNorm]
    fin_cases u <;> fin_cases v <;> simp [c4Dist]
  · simp [eucNorm, c4SquareEucSqNorm]
  · simp [eucNorm, c4SquareEucSqNorm]

/-- **Baseline contrast (`ℓ₁²` isometry)**: the exact same unit-square map `c4SquareEmbed` embeds
`c4Dist` isometrically (distortion `= 1`) into `(Fin 2 → ℝ, l1Dist)`. Thus the `√2` obstruction is
a Euclidean inner-product wall, not a dimension-2 obstruction. -/
theorem c4L1IsometricEmbedding :
    ∀ u v : Fin 4, l1Dist (c4SquareEmbed u) (c4SquareEmbed v) = c4Dist u v := by
  intro u v
  fin_cases u <;> fin_cases v <;>
    simp [l1Dist, c4SquareEmbed, c4Dist, Fin.sum_univ_two] <;> norm_num

/-! ## 2. 1D Projection Collapse: Claw `K_{1,3}` Distortion Walls (`≥ 2` on Leaves, Sharp `= 3`) -/

/-- Shortest-path graph metric on the claw `K_{1,3}` with center `0` and leaves `1, 2, 3`:
`0` on the diagonal, `1` between center and any leaf, and `2` between any two distinct leaves. -/
def clawDist (u v : Fin 4) : ℝ :=
  if u = v then 0
  else if u = 0 ∨ v = 0 then 1
  else 2

theorem clawDistSelf (u : Fin 4) : clawDist u u = 0 := by
  simp [clawDist]

theorem clawDistNonneg (u v : Fin 4) : 0 ≤ clawDist u v := by
  fin_cases u <;> fin_cases v <;> norm_num [clawDist]

theorem clawDistSymm (u v : Fin 4) : clawDist u v = clawDist v u := by
  fin_cases u <;> fin_cases v <;> norm_num [clawDist]

theorem clawDistEqZeroIff (u v : Fin 4) : clawDist u v = 0 ↔ u = v := by
  fin_cases u <;> fin_cases v <;> norm_num [clawDist]

theorem clawDistTriangle (u v w : Fin 4) : clawDist u w ≤ clawDist u v + clawDist v w := by
  fin_cases u <;> fin_cases v <;> fin_cases w <;> norm_num [clawDist]

/-- Pigeonhole on three leaves `{1, 2, 3}` relative to `f 0`: two distinct leaves lie on the same
side of `f 0` on the real line. -/
private theorem clawTwoLeavesSameSide (f : Fin 4 → ℝ) :
    ∃ i j : Fin 4, i ≠ j ∧ i ≠ 0 ∧ j ≠ 0 ∧
      ((f 0 ≤ f i ∧ f 0 ≤ f j) ∨ (f i ≤ f 0 ∧ f j ≤ f 0)) := by
  by_cases h1 : f 0 ≤ f 1
  · by_cases h2 : f 0 ≤ f 2
    · exact ⟨1, 2, by decide, by decide, by decide, Or.inl ⟨h1, h2⟩⟩
    · by_cases h3 : f 0 ≤ f 3
      · exact ⟨1, 3, by decide, by decide, by decide, Or.inl ⟨h1, h3⟩⟩
      · exact ⟨2, 3, by decide, by decide, by decide, Or.inr ⟨le_of_not_ge h2, le_of_not_ge h3⟩⟩
  · by_cases h2 : f 0 ≤ f 2
    · by_cases h3 : f 0 ≤ f 3
      · exact ⟨2, 3, by decide, by decide, by decide, Or.inl ⟨h2, h3⟩⟩
      · exact ⟨1, 3, by decide, by decide, by decide, Or.inr ⟨le_of_not_ge h1, le_of_not_ge h3⟩⟩
    · exact ⟨1, 2, by decide, by decide, by decide, Or.inr ⟨le_of_not_ge h1, le_of_not_ge h2⟩⟩

/-- **1D claw leaf-contraction wall**: for ANY non-expanding 1D embedding `f : Fin 4 → ℝ` of
`clawDist`, two distinct leaves lie on the same side of `f 0` and therefore contract by at least a
factor of `2`: `∃ i j : Fin 4, i ≠ j ∧ 2 * |f i - f j| ≤ clawDist i j`. -/
theorem clawOneDimDistortionWall (f : Fin 4 → ℝ)
    (hLip : ∀ u v : Fin 4, |f u - f v| ≤ clawDist u v) :
    ∃ i j : Fin 4, i ≠ j ∧ 2 * |f i - f j| ≤ clawDist i j := by
  obtain ⟨i, j, hij, hi0, hj0, hSide⟩ := clawTwoLeavesSameSide f
  have hDist : clawDist i j = 2 := by
    simp [clawDist, hij, hi0, hj0]
  have hiEdge : |f i - f 0| ≤ 1 := by
    have h := hLip i 0
    have hd : clawDist i 0 = 1 := by simp [clawDist, hi0]
    linarith
  have hjEdge : |f j - f 0| ≤ 1 := by
    have h := hLip j 0
    have hd : clawDist j 0 = 1 := by simp [clawDist, hj0]
    linarith
  refine ⟨i, j, hij, ?_⟩
  rw [hDist]
  suffices |f i - f j| ≤ 1 by linarith
  rw [abs_le] at hiEdge hjEdge ⊢
  rcases hSide with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · constructor <;> linarith
  · constructor <;> linarith

/-- **Exact 1D claw distortion wall (`≥ 3`)**: in fact, any non-expanding 1D embedding
`f : Fin 4 → ℝ` of `clawDist` contracts some distinct pair (either a center-leaf edge or a
same-side leaf pair) by at least a factor of `3`. -/
theorem clawOneDimExactDistortionWall (f : Fin 4 → ℝ)
    (hLip : ∀ u v : Fin 4, |f u - f v| ≤ clawDist u v) :
    ∃ u v : Fin 4, u ≠ v ∧ 3 * |f u - f v| ≤ clawDist u v := by
  obtain ⟨i, j, hij, hi0, hj0, hSide⟩ := clawTwoLeavesSameSide f
  by_contra hNo
  push Not at hNo
  have hDi0 : clawDist i 0 = 1 := by simp [clawDist, hi0]
  have hDj0 : clawDist j 0 = 1 := by simp [clawDist, hj0]
  have hDij : clawDist i j = 2 := by simp [clawDist, hij, hi0, hj0]
  have hL1 : 1 < 3 * |f i - f 0| := by simpa [hDi0] using hNo i 0 hi0
  have hL2 : 1 < 3 * |f j - f 0| := by simpa [hDj0] using hNo j 0 hj0
  have hL3 : 2 < 3 * |f i - f j| := by simpa [hDij] using hNo i j hij
  have hU1 : |f i - f 0| ≤ 1 := by simpa [hDi0] using hLip i 0
  have hU2 : |f j - f 0| ≤ 1 := by simpa [hDj0] using hLip j 0
  rcases hSide with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · have hA : |f i - f 0| = f i - f 0 := abs_of_nonneg (by linarith)
    have hB : |f j - f 0| = f j - f 0 := abs_of_nonneg (by linarith)
    rw [hA] at hL1 hU1
    rw [hB] at hL2 hU2
    rcases le_total (f i) (f j) with hle | hle
    · have hC : |f i - f j| = f j - f i := by
        rw [abs_of_nonpos (by linarith)]; ring
      rw [hC] at hL3
      linarith
    · have hC : |f i - f j| = f i - f j := abs_of_nonneg (by linarith)
      rw [hC] at hL3
      linarith
  · have hA : |f i - f 0| = f 0 - f i := by
      rw [abs_of_nonpos (by linarith)]; ring
    have hB : |f j - f 0| = f 0 - f j := by
      rw [abs_of_nonpos (by linarith)]; ring
    rw [hA] at hL1 hU1
    rw [hB] at hL2 hU2
    rcases le_total (f i) (f j) with hle | hle
    · have hC : |f i - f j| = f j - f i := by
        rw [abs_of_nonpos (by linarith)]; ring
      rw [hC] at hL3
      linarith
    · have hC : |f i - f j| = f i - f j := abs_of_nonneg (by linarith)
      rw [hC] at hL3
      linarith

/-- Scale-invariant bi-Lipschitz formulation of the exact 1D claw distortion wall:
if `c₁ * clawDist u v ≤ |f u - f v| ≤ c₂ * clawDist u v` with `0 < c₁`, then `3 * c₁ ≤ c₂`. -/
theorem clawOneDimBiLipschitzLowerBound {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (f : Fin 4 → ℝ)
    (hBiLip : ∀ u v : Fin 4,
      c₁ * clawDist u v ≤ |f u - f v| ∧ |f u - f v| ≤ c₂ * clawDist u v) :
    3 * c₁ ≤ c₂ := by
  have hc₂Pos : 0 < c₂ := by
    have h := hBiLip 0 1
    have hd : clawDist 0 1 = 1 := by norm_num [clawDist]
    rw [hd] at h
    linarith
  let g : Fin 4 → ℝ := fun u => c₂⁻¹ * f u
  have hgLip : ∀ u v : Fin 4, |g u - g v| ≤ clawDist u v := by
    intro u v
    have hEq : g u - g v = c₂⁻¹ * (f u - f v) := by simp [g]; ring
    rw [hEq, abs_mul, abs_of_pos (inv_pos.mpr hc₂Pos)]
    have hUp := (hBiLip u v).2
    have hMul := mul_le_mul_of_nonneg_left hUp (le_of_lt (inv_pos.mpr hc₂Pos))
    have hCancel : c₂⁻¹ * (c₂ * clawDist u v) = clawDist u v := by
      field_simp [ne_of_gt hc₂Pos]
    linarith
  obtain ⟨u, v, huv, hContract⟩ := clawOneDimExactDistortionWall g hgLip
  have hDistPos : 0 < clawDist u v := by
    have hnn := clawDistNonneg u v
    have hne : clawDist u v ≠ 0 := fun h0 => huv ((clawDistEqZeroIff u v).mp h0)
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  have hEq : g u - g v = c₂⁻¹ * (f u - f v) := by simp [g]; ring
  rw [hEq, abs_mul, abs_of_pos (inv_pos.mpr hc₂Pos)] at hContract
  have hLow := (hBiLip u v).1
  have h1 : 3 * (c₂⁻¹ * (c₁ * clawDist u v)) ≤ clawDist u v := by
    have hStep := mul_le_mul_of_nonneg_left hLow (le_of_lt (inv_pos.mpr hc₂Pos))
    linarith
  have h2 : 3 * c₁ * clawDist u v ≤ c₂ * clawDist u v := by
    have hMul := mul_le_mul_of_nonneg_left h1 (le_of_lt hc₂Pos)
    have hSimplify : c₂ * (3 * (c₂⁻¹ * (c₁ * clawDist u v))) = 3 * c₁ * clawDist u v := by
      field_simp [ne_of_gt hc₂Pos]
    linarith
  nlinarith

/-- Optimal 1D embedding of the claw `K_{1,3}`: `0 ↦ 0`, `1 ↦ -1`, `2 ↦ 1 / 3`, `3 ↦ 1`,
attaining exact bi-Lipschitz distortion `3`. -/
noncomputable def clawLineEmbed : Fin 4 → ℝ
  | 0 => 0
  | 1 => -1
  | 2 => 1 / 3
  | 3 => 1

/-- **Sharpness of the 1D claw distortion `= 3` wall**: `clawLineEmbed` is non-expanding and
satisfies `clawDist u v ≤ 3 * |clawLineEmbed u - clawLineEmbed v|` for every pair `u, v : Fin 4`. -/
theorem clawOneDimDistortionSharp :
    (∀ u v : Fin 4, |clawLineEmbed u - clawLineEmbed v| ≤ clawDist u v) ∧
    (∀ u v : Fin 4, clawDist u v ≤ 3 * |clawLineEmbed u - clawLineEmbed v|) ∧
    3 * |clawLineEmbed 0 - clawLineEmbed 2| = clawDist 0 2 ∧
    3 * |clawLineEmbed 2 - clawLineEmbed 3| = clawDist 2 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v
    fin_cases u <;> fin_cases v <;> norm_num [clawLineEmbed, clawDist]
  · intro u v
    fin_cases u <;> fin_cases v <;> norm_num [clawLineEmbed, clawDist]
  · simp [clawLineEmbed, clawDist]
  · simp [clawLineEmbed, clawDist]
    norm_num

/-- Standard-basis embedding of the claw `K_{1,3}` into `Fin 3 → ℝ`:
`0 ↦ (0, 0, 0)` and leaves `1, 2, 3` map to the three standard basis vectors. -/
def clawL1Embed : Fin 4 → (Fin 3 → ℝ)
  | 0 => ![0, 0, 0]
  | 1 => ![1, 0, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![0, 0, 1]

/-- **Baseline contrast (`ℓ₁³` isometry)**: `clawL1Embed` embeds `clawDist` isometrically
(distortion `= 1`) into `(Fin 3 → ℝ, l1Dist)`, showing the `≥ 2` / `= 3` obstruction is specific
to 1D linear order. -/
theorem clawL1IsometricEmbedding :
    ∀ u v : Fin 4, l1Dist (clawL1Embed u) (clawL1Embed v) = clawDist u v := by
  intro u v
  fin_cases u <;> fin_cases v <;>
    simp [l1Dist, clawL1Embed, clawDist, Fin.sum_univ_three] <;> norm_num

/-! ## 3. Binary Hamming Sphere-Packing Capacity Bound & `FiniteLog.PrefixSplit` -/

/-- Hamming distance between two binary words of length `n`. -/
def hammingDist {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card

/-- Closed Hamming ball of radius `t` centered at `x : Fin n → Bool`. -/
def hammingBall {n : ℕ} (x : Fin n → Bool) (t : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun y => hammingDist x y ≤ t)

/-- Componentwise XOR on `Fin n → Bool`. -/
def xorWord {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (x i) (y i)

theorem hammingDistSelf {n : ℕ} (x : Fin n → Bool) : hammingDist x x = 0 := by
  simp [hammingDist]

theorem hammingDistComm {n : ℕ} (x y : Fin n → Bool) : hammingDist x y = hammingDist y x := by
  unfold hammingDist
  congr 1
  ext i
  simp [ne_comm]

theorem hammingDistEqZeroIff {n : ℕ} (x y : Fin n → Bool) : hammingDist x y = 0 ↔ x = y := by
  constructor
  · intro h
    unfold hammingDist at h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    ext i
    by_contra hne
    exact h (Finset.mem_univ i) hne
  · intro h
    subst h
    exact hammingDistSelf x

/-- Triangle inequality for binary Hamming distance. -/
theorem hammingDist_triangle {n : ℕ} (x y z : Fin n → Bool) :
    hammingDist x z ≤ hammingDist x y + hammingDist y z := by
  unfold hammingDist
  have hSub :
      Finset.univ.filter (fun i : Fin n => x i ≠ z i) ⊆
        Finset.univ.filter (fun i : Fin n => x i ≠ y i) ∪
        Finset.univ.filter (fun i : Fin n => y i ≠ z i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_contra hBoth
    push Not at hBoth
    exact hi (hBoth.1.trans hBoth.2)
  exact (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)

private theorem boolXorInvolutive (a b : Bool) : xor a (xor a b) = b := by
  cases a <;> cases b <;> rfl

private theorem boolNeXorLeft (a b : Bool) : (a ≠ xor a b) ↔ (false ≠ b) := by
  cases a <;> cases b <;> decide

theorem xorWordInvolutive {n : ℕ} (x y : Fin n → Bool) : xorWord x (xorWord x y) = y := by
  ext i
  exact boolXorInvolutive (x i) (y i)

theorem hammingDistZeroXor {n : ℕ} (x y : Fin n → Bool) :
    hammingDist (fun _ : Fin n => false) (xorWord x y) = hammingDist x y := by
  unfold hammingDist xorWord
  congr 1
  ext i
  simp

theorem hammingDistXorRight {n : ℕ} (x z : Fin n → Bool) :
    hammingDist x (xorWord x z) = hammingDist (fun _ : Fin n => false) z := by
  unfold hammingDist xorWord
  congr 1
  ext i
  simp [boolNeXorLeft]

/-- Translation invariance of Hamming ball cardinality: the XOR involution `y ↦ xorWord x y`
bijects `hammingBall x t` onto `hammingBall (fun _ => false) t`. -/
theorem hammingBallCard_eq {n : ℕ} (x : Fin n → Bool) (t : ℕ) :
    (hammingBall x t).card = (hammingBall (fun _ : Fin n => false) t).card := by
  refine Finset.card_bij (fun y _ => xorWord x y) ?_ ?_ ?_
  · intro y hy
    simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [hammingDistZeroXor]
    exact hy
  · intro y₁ _ y₂ _ hEq
    have := congrArg (xorWord x) hEq
    simpa [xorWordInvolutive] using this
  · intro z hz
    refine ⟨xorWord x z, ?_, xorWordInvolutive x z⟩
    simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [hammingDistXorRight]
    exact hz

/-- Codewords at Hamming distance at least `2 * t + 1` have pairwise disjoint radius-`t` balls. -/
theorem hammingBallsPairwiseDisjoint {n t : ℕ} (C : Finset (Fin n → Bool))
    (hMin : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * t + 1 ≤ hammingDist x y) :
    (C : Set (Fin n → Bool)).PairwiseDisjoint (fun x => hammingBall x t) := by
  intro x hx y hy hxy
  change Disjoint (hammingBall x t) (hammingBall y t)
  rw [Finset.disjoint_left]
  intro z hzx hzy
  simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and] at hzx hzy
  have hDist := hMin x hx y hy hxy
  have hTri := hammingDist_triangle x z y
  rw [hammingDistComm z y] at hTri
  omega

/-- **Exact binary Hamming sphere-packing bound**: every `t`-error-correcting codebook
`C : Finset (Fin n → Bool)` (pairwise minimum distance `≥ 2 * t + 1`) satisfies
`C.card * (hammingBall (fun _ : Fin n => false) t).card ≤ 2 ^ n`. -/
theorem hammingSpherePackingBound {n t : ℕ} (C : Finset (Fin n → Bool))
    (hMin : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * t + 1 ≤ hammingDist x y) :
    C.card * (hammingBall (fun _ : Fin n => false) t).card ≤ 2 ^ n := by
  have hDisj := hammingBallsPairwiseDisjoint C hMin
  have hCardUnion :
      (C.biUnion (fun x => hammingBall x t)).card =
        C.card * (hammingBall (fun _ : Fin n => false) t).card := by
    rw [Finset.card_biUnion (fun x hx y hy hxy => hDisj hx hy hxy)]
    calc
      ∑ x ∈ C, (hammingBall x t).card
          = ∑ _x ∈ C, (hammingBall (fun _ : Fin n => false) t).card := by
              refine Finset.sum_congr rfl fun x _ => hammingBallCard_eq x t
      _ = C.card * (hammingBall (fun _ : Fin n => false) t).card := by
              rw [Finset.sum_const, smul_eq_mul]
  have hSub : C.biUnion (fun x => hammingBall x t) ⊆ Finset.univ := Finset.subset_univ _
  have hLe := Finset.card_le_card hSub
  rw [hCardUnion, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hLe
  exact hLe

/-- **Capacity-overflow ball collision**: whenever `2 ^ n < C.card * ballCard`, some two distinct
codewords `x, y ∈ C` share a received word `z` within Hamming distance `t` of both. -/
theorem hammingBallCollisionOfExceedsPacking {n t : ℕ} (C : Finset (Fin n → Bool))
    (hOver : 2 ^ n < C.card * (hammingBall (fun _ : Fin n => false) t).card) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ∃ z : Fin n → Bool,
      hammingDist x z ≤ t ∧ hammingDist y z ≤ t := by
  by_contra hNo
  have hDisj : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (hammingBall x t) (hammingBall y t) := by
    intro x hx y hy hxy
    rw [Finset.disjoint_left]
    intro z hzx hzy
    simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and] at hzx hzy
    exact hNo ⟨x, hx, y, hy, hxy, z, hzx, hzy⟩
  have hCardUnion :
      (C.biUnion (fun x => hammingBall x t)).card =
        C.card * (hammingBall (fun _ : Fin n => false) t).card := by
    rw [Finset.card_biUnion hDisj]
    calc
      ∑ x ∈ C, (hammingBall x t).card
          = ∑ _x ∈ C, (hammingBall (fun _ : Fin n => false) t).card := by
              refine Finset.sum_congr rfl fun x _ => hammingBallCard_eq x t
      _ = C.card * (hammingBall (fun _ : Fin n => false) t).card := by
              rw [Finset.sum_const, smul_eq_mul]
  have hLe := Finset.card_le_card (Finset.subset_univ (C.biUnion (fun x => hammingBall x t)))
  rw [hCardUnion, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hLe
  omega

/-- Admitted `t`-error channel transmission pairs `(transmitted, received)` for codebook `C`. -/
def AdmittedChannel {n : ℕ} (C : Finset (Fin n → Bool)) (t : ℕ)
    (p : (Fin n → Bool) × (Fin n → Bool)) : Prop :=
  p.1 ∈ C ∧ hammingDist p.1 p.2 ≤ t

/-- Received-word observation prefix (invariant across any horizon `T`). -/
def receivedObs {n : ℕ} (_T : Nat) (p : (Fin n → Bool) × (Fin n → Bool)) : Fin n → Bool :=
  p.2

/-- **Sphere-packing overflow induces a `FiniteLog.PrefixSplit` and `Observation.FiberSplit`**:
if `2 ^ n < C.card * ballCard`, then some codeword `x ∈ C` splits a received-word fiber at every
horizon `T`, refuting every `FiniteLog.ExactPrefixCert` and silencing every `FiniteLog.SoundAlarm`
for decoding whether `x` was transmitted. -/
theorem hammingCodeCapacityCollisionPrefixSplit {n t : ℕ} (C : Finset (Fin n → Bool))
    (hOver : 2 ^ n < C.card * (hammingBall (fun _ : Fin n => false) t).card) :
    ∃ x ∈ C,
      (∀ T : Nat,
        PrefixSplit (receivedObs (n := n)) (AdmittedChannel C t) (fun p => p.1 = x) T ∧
        ¬ ExactPrefixCert (receivedObs (n := n)) (AdmittedChannel C t) (fun p => p.1 = x) T ∧
        (∀ alarm : (Fin n → Bool) → Bool,
          SoundAlarm (receivedObs (n := n)) (AdmittedChannel C t) (fun p => p.1 = x) T alarm →
            ∃ b, AdmittedChannel C t b ∧ b.1 ≠ x ∧ alarm (receivedObs T b) = false)) ∧
      FiberSplit (fun s : {p // AdmittedChannel C t p} => s.1.2) (fun s => s.1.1 = x) := by
  obtain ⟨x, hx, y, hy, hxy, z, hxz, hyz⟩ := hammingBallCollisionOfExceedsPacking C hOver
  refine ⟨x, hx, ?_, ?_⟩
  · intro T
    have hSplit :
        PrefixSplit (receivedObs (n := n)) (AdmittedChannel C t) (fun p => p.1 = x) T :=
      ⟨(x, z), (y, z), ⟨hx, hxz⟩, ⟨hy, hyz⟩, rfl, rfl, Ne.symm hxy⟩
    refine ⟨hSplit, splitRefutesExactCert hSplit, fun alarm hSound =>
      splitPassesBad hSplit alarm hSound⟩
  · exact ⟨⟨(x, z), ⟨hx, hxz⟩⟩, ⟨(y, z), ⟨hy, hyz⟩⟩, rfl, rfl, Ne.symm hxy⟩

/-- The `3`-bit repetition code `{000, 111}` on `Fin 3 → Bool`. -/
def repCode3 : Finset (Fin 3 → Bool) :=
  {![false, false, false], ![true, true, true]}

theorem hammingBall3Radius1Card :
    (hammingBall (fun _ : Fin 3 => false) 1).card = 4 := by
  decide

/-- **Sharp concrete witness at `n = 3, t = 1`**:
- The radius-`1` Hamming ball on `Fin 3 → Bool` has size `4` and ambient size `2^3 = 8`.
- Every `1`-error-correcting codebook on `Fin 3 → Bool` satisfies `C.card ≤ 2`.
- `repCode3 = {000, 111}` attains `repCode3.card = 2`, minimum distance `≥ 3`, and exact packing
  saturation `repCode3.card * 4 = 8`. -/
theorem hamming3SpherePackingWitness :
    (hammingBall (fun _ : Fin 3 => false) 1).card = 4 ∧
    (∀ C : Finset (Fin 3 → Bool),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ hammingDist x y) → C.card ≤ 2) ∧
    repCode3.card = 2 ∧
    (∀ x ∈ repCode3, ∀ y ∈ repCode3, x ≠ y → 3 ≤ hammingDist x y) ∧
    repCode3.card * (hammingBall (fun _ : Fin 3 => false) 1).card = 2 ^ 3 := by
  have hBall : (hammingBall (fun _ : Fin 3 => false) 1).card = 4 := hammingBall3Radius1Card
  have hRepCard : repCode3.card = 2 := by decide
  have hRepMin : ∀ x ∈ repCode3, ∀ y ∈ repCode3, x ≠ y → 3 ≤ hammingDist x y := by decide
  refine ⟨hBall, ?_, hRepCard, hRepMin, ?_⟩
  · intro C hMin
    have hBound := hammingSpherePackingBound (n := 3) (t := 1) C hMin
    rw [hBall] at hBound
    omega
  · rw [hRepCard, hBall]
    norm_num

/-- **Concrete `n = 3, t = 1` over-capacity `PrefixSplit`**: ANY codebook `C : Finset (Fin 3 → Bool)`
with `3 ≤ C.card` overflows the sphere-packing ceiling (`8 < C.card * 4`), forcing a radius-`1`
ball collision and an exact `FiniteLog.PrefixSplit` under `1`-error decoding. -/
theorem hamming3OverCapacityPrefixSplit (C : Finset (Fin 3 → Bool)) (hCard : 3 ≤ C.card) :
    ∃ x ∈ C,
      (∀ T : Nat,
        PrefixSplit (receivedObs (n := 3)) (AdmittedChannel C 1) (fun p => p.1 = x) T ∧
        ¬ ExactPrefixCert (receivedObs (n := 3)) (AdmittedChannel C 1) (fun p => p.1 = x) T ∧
        (∀ alarm : (Fin 3 → Bool) → Bool,
          SoundAlarm (receivedObs (n := 3)) (AdmittedChannel C 1) (fun p => p.1 = x) T alarm →
            ∃ b, AdmittedChannel C 1 b ∧ b.1 ≠ x ∧ alarm (receivedObs T b) = false)) ∧
      FiberSplit (fun s : {p // AdmittedChannel C 1 p} => s.1.2) (fun s => s.1.1 = x) := by
  have hOver : 2 ^ 3 < C.card * (hammingBall (fun _ : Fin 3 => false) 1).card := by
    rw [hammingBall3Radius1Card]
    omega
  exact hammingCodeCapacityCollisionPrefixSplit C hOver

/-- **Positive counterpart for `repCode3`**: at capacity `C.card = 2`, `repCode3` has zero
`PrefixSplit` and admits an exact `FiniteLog.ExactPrefixCert` (radius-`1` ball membership decoder)
for every codeword `x ∈ repCode3` at every horizon `T`. -/
theorem hamming3RepCodeExactPrefixCert (x : Fin 3 → Bool) (hx : x ∈ repCode3) (T : Nat) :
    ¬ PrefixSplit (receivedObs (n := 3)) (AdmittedChannel repCode3 1) (fun p => p.1 = x) T ∧
    ExactPrefixCert (receivedObs (n := 3)) (AdmittedChannel repCode3 1) (fun p => p.1 = x) T := by
  have hMin : ∀ a ∈ repCode3, ∀ b ∈ repCode3, a ≠ b → 3 ≤ hammingDist a b := by decide
  have hCert :
      ExactPrefixCert (receivedObs (n := 3)) (AdmittedChannel repCode3 1) (fun p => p.1 = x) T := by
    refine ⟨fun r => hammingDist x r ≤ 1, fun p hp => ?_⟩
    rcases hp with ⟨hpMem, hpDist⟩
    constructor
    · intro hEq
      subst hEq
      exact hpDist
    · intro hxDist
      dsimp [receivedObs] at hxDist
      by_contra hne
      have h3 := hMin p.1 hpMem x hx hne
      have hTri := hammingDist_triangle p.1 p.2 x
      rw [hammingDistComm p.2 x] at hTri
      omega
  exact ⟨fun hSplit => splitRefutesExactCert hSplit hCert, hCert⟩

end Dao.Analysis.Geometry.MetricEmbeddingDistortion
