import Dao.Core.Kernel.Observation
import Dao.Core.Meta
import Dao.Analysis.Geometry.BaseNorm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
# Finite-Dimensional Euclidean Projections, Welch Bound & Bessel Decay (`Dao.Analysis.Geometry.EuclideanProjection`)

Proved inside this model:
- Explicit Euclidean inner product `eucDot`, norm `eucNorm`, orthogonal projections, and
  `welchFrameLowerBound` / `orthogonalRecordCapacityLeDim`.
- `algebraicWindowEqThreeOne` (compat alias `conditionalSpacetimeWindow3Plus1`): arithmetic
  equivalence `(t = 1 ∧ d ≤ 3 ∧ 3 ≤ d) ↔ (d = 3 ∧ t = 1)` and Ehrenfest radial minimum at `d = 3`.
- `besselBroadcastInnerProductDecay` (compat alias `broadcastRedundancyCoherenceDecay`): Euclidean
  Bessel bound and `1 / √K` decay over `Fin d → ℝ`.

External assumptions & scope (DE-30):
- Split from the former `Operational.lean` (§5). Physical spacetime and quantum-channel readings are
  informal interpretations outside the Lean types.
- Standard Mathlib axioms only (`0 sorryAx`).

Contract:
- Domain-free Rank-1 substrate (`Dao.Analysis.Geometry`).
-/

namespace Dao.Analysis.Geometry.EuclideanProjection

open scoped BigOperators RealInnerProductSpace
open Dao.Core.Kernel.Observation

/-! ## 5. Finite-Dimensional Euclidean Geometry, Orthogonal Projections & Welch Bound -/

/-- Explicit Euclidean inner product on `Fin d → ℝ`. -/
def eucDot {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, x i * y i

/-- Squared Euclidean norm `∑ i, (x i)^2` on `Fin d → ℝ`. -/
def eucSqNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  eucDot x x

/-- Explicit Euclidean `ℓ²` norm `√(∑ i, (x i)^2)` on `Fin d → ℝ`. -/
noncomputable def eucNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (eucSqNorm x)

theorem toLpInnerEqEucDot {d : ℕ} (x y : Fin d → ℝ) :
    ⟪(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)), WithLp.toLp 2 y⟫ = eucDot x y := by
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial]
  simp [eucDot, dotProduct, mul_comm]

theorem toLpNormSqEqEucSqNorm {d : ℕ} (x : Fin d → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ ^ 2 = eucSqNorm x := by
  rw [← real_inner_self_eq_norm_sq, toLpInnerEqEucDot, eucSqNorm]

theorem eucSpaceNormEqEucNorm {d : ℕ} (x : Fin d → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ = eucNorm x := by
  rw [norm_eq_sqrt_real_inner, toLpInnerEqEucDot]
  rfl

theorem eucDotComm {d : ℕ} (x y : Fin d → ℝ) :
    eucDot x y = eucDot y x := by
  rw [← toLpInnerEqEucDot, ← toLpInnerEqEucDot, real_inner_comm]

theorem eucDotZeroLeft {d : ℕ} (y : Fin d → ℝ) :
    eucDot 0 y = 0 := by
  simp [eucDot]

theorem eucDotZeroRight {d : ℕ} (x : Fin d → ℝ) :
    eucDot x 0 = 0 := by
  simp [eucDot]

theorem eucDotAddLeft {d : ℕ} (x y z : Fin d → ℝ) :
    eucDot (x + y) z = eucDot x z + eucDot y z := by
  rw [← toLpInnerEqEucDot, WithLp.toLp_add, inner_add_left,
    toLpInnerEqEucDot, toLpInnerEqEucDot]

theorem eucDotAddRight {d : ℕ} (x y z : Fin d → ℝ) :
    eucDot x (y + z) = eucDot x y + eucDot x z := by
  rw [← toLpInnerEqEucDot, WithLp.toLp_add, inner_add_right,
    toLpInnerEqEucDot, toLpInnerEqEucDot]

theorem eucDotSubLeft {d : ℕ} (x y z : Fin d → ℝ) :
    eucDot (x - y) z = eucDot x z - eucDot y z := by
  rw [← toLpInnerEqEucDot, WithLp.toLp_sub, inner_sub_left,
    toLpInnerEqEucDot, toLpInnerEqEucDot]

theorem eucDotSubRight {d : ℕ} (x y z : Fin d → ℝ) :
    eucDot x (y - z) = eucDot x y - eucDot x z := by
  rw [← toLpInnerEqEucDot, WithLp.toLp_sub, inner_sub_right,
    toLpInnerEqEucDot, toLpInnerEqEucDot]

theorem eucDotNegLeft {d : ℕ} (x y : Fin d → ℝ) :
    eucDot (-x) y = -eucDot x y := by
  rw [← toLpInnerEqEucDot, WithLp.toLp_neg, inner_neg_left, toLpInnerEqEucDot]

theorem eucDotNegRight {d : ℕ} (x y : Fin d → ℝ) :
    eucDot x (-y) = -eucDot x y := by
  rw [← toLpInnerEqEucDot, WithLp.toLp_neg, inner_neg_right, toLpInnerEqEucDot]

theorem eucDotSmulLeft {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    eucDot (c • x) y = c * eucDot x y := by
  rw [← toLpInnerEqEucDot, WithLp.toLp_smul, real_inner_smul_left, toLpInnerEqEucDot]

theorem eucDotSmulRight {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    eucDot x (c • y) = c * eucDot x y := by
  rw [← toLpInnerEqEucDot, WithLp.toLp_smul, real_inner_smul_right, toLpInnerEqEucDot]

theorem eucSqNormNonneg {d : ℕ} (x : Fin d → ℝ) :
    0 ≤ eucSqNorm x := by
  rw [← toLpNormSqEqEucSqNorm]
  positivity

theorem eucSqNormZero {d : ℕ} :
    eucSqNorm (0 : Fin d → ℝ) = 0 := by
  simp [eucSqNorm, eucDot]

theorem eucSqNormNeg {d : ℕ} (x : Fin d → ℝ) :
    eucSqNorm (-x) = eucSqNorm x := by
  rw [← toLpNormSqEqEucSqNorm, ← toLpNormSqEqEucSqNorm, WithLp.toLp_neg, norm_neg]

theorem eucSqNormEqZeroIff {d : ℕ} (x : Fin d → ℝ) :
    eucSqNorm x = 0 ↔ x = 0 := by
  rw [← toLpNormSqEqEucSqNorm, sq_eq_zero_iff, norm_eq_zero, WithLp.toLp_eq_zero]

theorem eucSqNormAdd {d : ℕ} (x y : Fin d → ℝ) :
    eucSqNorm (x + y) = eucSqNorm x + 2 * eucDot x y + eucSqNorm y := by
  simp only [← toLpNormSqEqEucSqNorm, ← toLpInnerEqEucDot, WithLp.toLp_add]
  exact norm_add_sq_real _ _

theorem eucSqNormSub {d : ℕ} (x y : Fin d → ℝ) :
    eucSqNorm (x - y) = eucSqNorm x - 2 * eucDot x y + eucSqNorm y := by
  simp only [← toLpNormSqEqEucSqNorm, ← toLpInnerEqEucDot, WithLp.toLp_sub]
  exact norm_sub_sq_real _ _

theorem eucSqNormSmul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    eucSqNorm (c • x) = c ^ 2 * eucSqNorm x := by
  rw [← toLpNormSqEqEucSqNorm, ← toLpNormSqEqEucSqNorm,
    WithLp.toLp_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem eucNormNonneg {d : ℕ} (x : Fin d → ℝ) :
    0 ≤ eucNorm x :=
  Real.sqrt_nonneg _

theorem eucNormSq {d : ℕ} (x : Fin d → ℝ) :
    (eucNorm x) ^ 2 = eucSqNorm x := by
  rw [← eucSpaceNormEqEucNorm, toLpNormSqEqEucSqNorm]

theorem eucNormZero {d : ℕ} :
    eucNorm (0 : Fin d → ℝ) = 0 := by
  simp [eucNorm, eucSqNormZero]

theorem eucNormNeg {d : ℕ} (x : Fin d → ℝ) :
    eucNorm (-x) = eucNorm x := by
  rw [← eucSpaceNormEqEucNorm, ← eucSpaceNormEqEucNorm, WithLp.toLp_neg, norm_neg]

theorem eucNormSubComm {d : ℕ} (x y : Fin d → ℝ) :
    eucNorm (x - y) = eucNorm (y - x) := by
  rw [← eucSpaceNormEqEucNorm, ← eucSpaceNormEqEucNorm,
    WithLp.toLp_sub, WithLp.toLp_sub, norm_sub_rev]

theorem eucNormSmul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    eucNorm (c • x) = |c| * eucNorm x := by
  rw [← eucSpaceNormEqEucNorm, ← eucSpaceNormEqEucNorm,
    WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

theorem eucNormEqZeroIff {d : ℕ} (x : Fin d → ℝ) :
    eucNorm x = 0 ↔ x = 0 := by
  rw [← eucSpaceNormEqEucNorm, norm_eq_zero, WithLp.toLp_eq_zero]

theorem eucNormPosOfNeZero {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) :
    0 < eucNorm x :=
  lt_of_le_of_ne (eucNormNonneg x) fun h => hx ((eucNormEqZeroIff x).mp h.symm)

theorem eucDotSqLeMulEucSqNorm {d : ℕ} (x y : Fin d → ℝ) :
    (eucDot x y) ^ 2 ≤ eucSqNorm x * eucSqNorm y := by
  simp only [eucSqNorm, ← toLpInnerEqEucDot, sq]
  exact real_inner_mul_inner_self_le
    (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))
    (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin d))

theorem absEucDotLeMulEucNorm {d : ℕ} (x y : Fin d → ℝ) :
    |eucDot x y| ≤ eucNorm x * eucNorm y := by
  simp only [← toLpInnerEqEucDot, ← eucSpaceNormEqEucNorm]
  exact abs_real_inner_le_norm _ _

theorem eucDotLeMulEucNorm {d : ℕ} (x y : Fin d → ℝ) :
    eucDot x y ≤ eucNorm x * eucNorm y := by
  simp only [← toLpInnerEqEucDot, ← eucSpaceNormEqEucNorm]
  exact real_inner_le_norm _ _

theorem eucNormAddLe {d : ℕ} (x y : Fin d → ℝ) :
    eucNorm (x + y) ≤ eucNorm x + eucNorm y := by
  simp only [← eucSpaceNormEqEucNorm, WithLp.toLp_add]
  exact norm_add_le _ _

theorem eucNormSubLe {d : ℕ} (x y : Fin d → ℝ) :
    eucNorm (x - y) ≤ eucNorm x + eucNorm y := by
  simp only [← eucSpaceNormEqEucNorm, WithLp.toLp_sub]
  exact norm_sub_le _ _

/-- Orthogonal projection structure on `Fin d → ℝ` (`idempotent` and `symmetric` under `eucDot`). -/
structure OrthogonalProjection (d : ℕ) where
  proj : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)
  idempotent : ∀ x, proj (proj x) = proj x
  symmetric : ∀ x y, eucDot (proj x) y = eucDot x (proj y)

/-- Rank-1 orthogonal complement linear map `x ↦ x - ⟨x, u⟩ u`. -/
noncomputable def rankOneOrthComp {d : ℕ} (u : Fin d → ℝ) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun x := x - (eucDot x u) • u
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eucDotAddLeft]
    ring
  map_smul' r x := by
    ext i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, eucDotSmulLeft, RingHom.id_apply]
    ring

theorem orthProjPythagoras {d : ℕ} (P : OrthogonalProjection d) (x : Fin d → ℝ) :
    eucSqNorm (P.proj x) + eucSqNorm (x - P.proj x) = eucSqNorm x := by
  have hcross : eucDot (x - P.proj x) (P.proj x) = 0 := by
    rw [eucDotSubLeft, P.symmetric x (P.proj x), P.idempotent x, sub_self]
  have hadd : P.proj x + (x - P.proj x) = x := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hsq := eucSqNormAdd (P.proj x) (x - P.proj x)
  rw [hadd, eucDotComm (P.proj x) (x - P.proj x), hcross, mul_zero, add_zero] at hsq
  exact hsq.symm

theorem orthProjNormSqLe {d : ℕ} (P : OrthogonalProjection d) (x : Fin d → ℝ) :
    eucSqNorm (P.proj x) ≤ eucSqNorm x := by
  have hnn : 0 ≤ eucSqNorm (x - P.proj x) := eucSqNormNonneg _
  linarith [orthProjPythagoras P x]

theorem orthProjDotDecomp {d : ℕ} (P : OrthogonalProjection d) (u v : Fin d → ℝ) :
    eucDot u v = eucDot (P.proj u) (P.proj v) + eucDot (u - P.proj u) (v - P.proj v) := by
  have h1 : eucDot (u - P.proj u) (P.proj v) = 0 := by
    rw [eucDotSubLeft, P.symmetric u (P.proj v), P.idempotent v, sub_self]
  have h2 : eucDot (P.proj u) (v - P.proj v) = 0 := by
    rw [P.symmetric u (v - P.proj v), map_sub, P.idempotent v, sub_self, eucDotZeroRight]
  have hu : u = P.proj u + (u - P.proj u) := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hv : v = P.proj v + (v - P.proj v) := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  calc
    eucDot u v = eucDot (P.proj u + (u - P.proj u)) (P.proj v + (v - P.proj v)) := by
          conv_lhs => rw [hu, hv]
    _ = eucDot (P.proj u) (P.proj v) + eucDot (P.proj u) (v - P.proj v) +
          (eucDot (u - P.proj u) (P.proj v) + eucDot (u - P.proj u) (v - P.proj v)) := by
          rw [eucDotAddLeft, eucDotAddRight, eucDotAddRight]
    _ = eucDot (P.proj u) (P.proj v) + eucDot (u - P.proj u) (v - P.proj v) := by
          rw [h1, h2]; ring

/-- **Orthogonal Projection Pythagoras & Triangle Bound:**
for unit vectors `u, v : Fin d → ℝ` with inner product `c = eucDot u v`, any orthogonal
projection `P` satisfies `|c| ≤ ‖P u‖₂ + ‖v - P v‖₂`, quadratic complement loss
`(|c| - δ)² ≤ ‖v‖₂² - ‖P v‖₂²` whenever `‖P u‖₂ ≤ δ ≤ |c|`, and a drop of at least `c²` when `P u = 0`. -/
theorem orthogonalProjectionTriangleBound {d : ℕ} (u v : Fin d → ℝ) {c δ : ℝ}
    (hu : eucSqNorm u = 1) (hv : eucSqNorm v = 1) (huv : eucDot u v = c)
    (P : OrthogonalProjection d) :
    |c| ≤ eucNorm (P.proj u) + eucNorm (v - P.proj v) ∧
    (eucNorm (P.proj u) ≤ δ → δ ≤ |c| →
      (|c| - δ) ^ 2 ≤ eucSqNorm v - eucSqNorm (P.proj v) ∧
      eucSqNorm (P.proj v) ≤ 1 - (|c| - δ) ^ 2) ∧
    (P.proj u = 0 →
      eucSqNorm (P.proj v) ≤ 1 - c ^ 2 ∧
      c ^ 2 ≤ eucSqNorm v - eucSqNorm (P.proj v)) := by
  have hPythU := orthProjPythagoras P u
  have hPythV := orthProjPythagoras P v
  have hPuNonneg : 0 ≤ eucSqNorm (P.proj u) := eucSqNormNonneg _
  have hVvNonneg : 0 ≤ eucSqNorm (v - P.proj v) := eucSqNormNonneg _
  have hUsubLe : eucNorm (u - P.proj u) ≤ 1 := by
    unfold eucNorm
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    linarith [hPythU, hPuNonneg, hu]
  have hPvLe : eucNorm (P.proj v) ≤ 1 := by
    unfold eucNorm
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    linarith [hPythV, hVvNonneg, hv]
  have hDecomp := orthProjDotDecomp P u v
  rw [huv] at hDecomp
  have hAbsC : |c| ≤ eucNorm (P.proj u) + eucNorm (v - P.proj v) := by
    have h1 : |c| ≤ |eucDot (P.proj u) (P.proj v)| +
        |eucDot (u - P.proj u) (v - P.proj v)| := by
      rw [hDecomp]
      exact abs_add_le _ _
    have hCS1 := absEucDotLeMulEucNorm (P.proj u) (P.proj v)
    have hCS2 := absEucDotLeMulEucNorm (u - P.proj u) (v - P.proj v)
    have hM1 : eucNorm (P.proj u) * eucNorm (P.proj v) ≤ eucNorm (P.proj u) * 1 :=
      mul_le_mul_of_nonneg_left hPvLe (eucNormNonneg _)
    have hM2 : eucNorm (u - P.proj u) * eucNorm (v - P.proj v) ≤ 1 * eucNorm (v - P.proj v) :=
      mul_le_mul_of_nonneg_right hUsubLe (eucNormNonneg _)
    linarith
  refine ⟨hAbsC, fun hLeak hδLe => ?_, fun hPu => ?_⟩
  · have hGapNonneg : 0 ≤ |c| - δ := sub_nonneg.mpr hδLe
    have hGapLe : |c| - δ ≤ eucNorm (v - P.proj v) := by linarith
    have hSq : (|c| - δ) ^ 2 ≤ (eucNorm (v - P.proj v)) ^ 2 := by
      nlinarith [hGapNonneg, eucNormNonneg (v - P.proj v)]
    rw [eucNormSq] at hSq
    have hDiffEq : eucSqNorm (v - P.proj v) = eucSqNorm v - eucSqNorm (P.proj v) := by
      linarith [hPythV]
    rw [hDiffEq] at hSq
    exact ⟨hSq, by linarith⟩
  · have hvu : eucDot v u = c := by rw [eucDotComm, huv]
    have hcompNorm : eucSqNorm (v - c • u) = 1 - c ^ 2 := by
      rw [eucSqNormSub, eucSqNormSmul, eucDotSmulRight, hv, hu, hvu]
      ring
    have hPeq : P.proj v = P.proj (v - c • u) := by
      rw [map_sub, map_smul, hPu, smul_zero, sub_zero]
    have hle : eucSqNorm (P.proj v) ≤ eucSqNorm (v - c • u) := by
      rw [hPeq]
      exact orthProjNormSqLe P (v - c • u)
    rw [hcompNorm] at hle
    exact ⟨hle, by linarith⟩

theorem rankOneOrthCompSharp {d : ℕ} (u v : Fin d → ℝ) {c : ℝ}
    (hu : eucSqNorm u = 1) (hv : eucSqNorm v = 1) (huv : eucDot u v = c) :
    rankOneOrthComp u u = 0 ∧
    eucSqNorm (rankOneOrthComp u v) = 1 - c ^ 2 ∧
    eucSqNorm v - eucSqNorm (rankOneOrthComp u v) = c ^ 2 := by
  have hvu : eucDot v u = c := by rw [eucDotComm, huv]
  have hcompNorm : eucSqNorm (v - c • u) = 1 - c ^ 2 := by
    rw [eucSqNormSub, eucSqNormSmul, eucDotSmulRight, hv, hu, hvu]
    ring
  have hkill : rankOneOrthComp u u = 0 := by
    ext i
    simp [rankOneOrthComp, show eucDot u u = 1 from hu]
  have hsharp : eucSqNorm (rankOneOrthComp u v) = 1 - c ^ 2 := by
    have hsub : rankOneOrthComp u v = v - c • u := by
      ext i
      simp [rankOneOrthComp, hvu]
    rw [hsub, hcompNorm]
  exact ⟨hkill, hsharp, by rw [hv, hsharp]; ring⟩

/-- Exact Frobenius-Gram / covariance-square trace identity on `Fin d → ℝ`. -/
theorem gramSqSumEqCovSqSum {M d : ℕ} (u : Fin M → Fin d → ℝ) :
    ∑ i : Fin M, ∑ j : Fin M, (eucDot (u i) (u j)) ^ 2 =
      ∑ k : Fin d, ∑ l : Fin d, (∑ i : Fin M, u i k * u i l) ^ 2 := by
  have hpair : ∀ i j : Fin M,
      (eucDot (u i) (u j)) ^ 2 =
        ∑ k : Fin d, ∑ l : Fin d, (u i k * u i l) * (u j k * u j l) := by
    intro i j
    rw [sq, eucDot, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  calc
    ∑ i : Fin M, ∑ j : Fin M, (eucDot (u i) (u j)) ^ 2
        = ∑ i : Fin M, ∑ j : Fin M,
            ∑ k : Fin d, ∑ l : Fin d, (u i k * u i l) * (u j k * u j l) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpair i j
    _ = ∑ i : Fin M, ∑ k : Fin d, ∑ l : Fin d,
          ∑ j : Fin M, (u i k * u i l) * (u j k * u j l) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k : Fin d, ∑ l : Fin d,
          ∑ i : Fin M, ∑ j : Fin M, (u i k * u i l) * (u j k * u j l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k : Fin d, ∑ l : Fin d, (∑ i : Fin M, u i k * u i l) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [sq, Finset.sum_mul_sum]

/-- **Welch Frame Lower Bound (P1 obstruction):**
for any `M` unit vectors `u : Fin M → Fin d → ℝ` (`eucSqNorm (u i) = 1`) with `1 ≤ d < M`:
1. Frobenius Gram sum satisfies `M^2 / d ≤ ∑_{i,j} ⟨u_i, u_j⟩^2`;
2. Off-diagonal Gram sum satisfies `M * (M - d) / d ≤ ∑_{i ≠ j} ⟨u_i, u_j⟩^2`;
3. Some distinct pair `(i, j)` (`i ≠ j`) satisfies `(M - d) / (d * (M - 1)) ≤ ⟨u_i, u_j⟩^2`. -/
@[pillar P1 obstruction]
theorem welchFrameLowerBound {M d : ℕ} (hd : 1 ≤ d) (hdM : d < M)
    (u : Fin M → Fin d → ℝ) (hu : ∀ i : Fin M, eucSqNorm (u i) = 1) :
    ((M : ℝ) ^ 2 / (d : ℝ) ≤ ∑ i : Fin M, ∑ j : Fin M, (eucDot (u i) (u j)) ^ 2) ∧
    ((M : ℝ) * ((M : ℝ) - (d : ℝ)) / (d : ℝ) ≤
      ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, (eucDot (u i) (u j)) ^ 2) ∧
    (∃ i j : Fin M,
      i ≠ j ∧ ((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1)) ≤ (eucDot (u i) (u j)) ^ 2) ∧
    (0 < ((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1))) := by
  have hdPos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM1Pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
    linarith
  have hMdPos : (0 : ℝ) < (M : ℝ) - (d : ℝ) := by
    have : (d : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hdM
    linarith
  have hFloorPos : 0 < ((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1)) :=
    div_pos hMdPos (mul_pos hdPos hM1Pos)
  let cov : Fin d → Fin d → ℝ := fun k l => ∑ i : Fin M, u i k * u i l
  have hdiag : ∑ k : Fin d, cov k k = (M : ℝ) := by
    calc
      ∑ k : Fin d, cov k k
          = ∑ i : Fin M, ∑ k : Fin d, u i k * u i k := Finset.sum_comm
      _ = ∑ i : Fin M, eucSqNorm (u i) := rfl
      _ = ∑ _i : Fin M, (1 : ℝ) := Finset.sum_congr rfl fun i _ => hu i
      _ = (M : ℝ) := by simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ => (1 : ℝ)) (fun k => cov k k)
  have hcs' : (M : ℝ) ^ 2 ≤ (d : ℝ) * ∑ k : Fin d, (cov k k) ^ 2 := by
    have h1 : ∑ k : Fin d, (1 : ℝ) * cov k k = (M : ℝ) := by
      simpa [one_mul] using hdiag
    have h2 : ∑ _k : Fin d, (1 : ℝ) ^ 2 = (d : ℝ) := by simp
    rw [h1, h2] at hcs
    exact hcs
  have hcovDiagLe : ∑ k : Fin d, (cov k k) ^ 2 ≤ ∑ k : Fin d, ∑ l : Fin d, (cov k l) ^ 2 := by
    refine Finset.sum_le_sum fun k _ => ?_
    exact Finset.single_le_sum (fun l _ => sq_nonneg (cov k l)) (Finset.mem_univ k)
  have hGramMul : (M : ℝ) ^ 2 ≤ (d : ℝ) * ∑ i : Fin M, ∑ j : Fin M, (eucDot (u i) (u j)) ^ 2 := by
    calc
      (M : ℝ) ^ 2 ≤ (d : ℝ) * ∑ k : Fin d, (cov k k) ^ 2 := hcs'
      _ ≤ (d : ℝ) * ∑ k : Fin d, ∑ l : Fin d, (cov k l) ^ 2 :=
          mul_le_mul_of_nonneg_left hcovDiagLe hdPos.le
      _ = (d : ℝ) * ∑ i : Fin M, ∑ j : Fin M, (eucDot (u i) (u j)) ^ 2 := by
          rw [gramSqSumEqCovSqSum]
  have hGramGe : (M : ℝ) ^ 2 / (d : ℝ) ≤ ∑ i : Fin M, ∑ j : Fin M, (eucDot (u i) (u j)) ^ 2 :=
    (div_le_iff₀ hdPos).mpr (by rw [mul_comm]; exact hGramMul)
  have hSplit :
      ∑ i : Fin M, ∑ j : Fin M, (eucDot (u i) (u j)) ^ 2 =
        (M : ℝ) + ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, (eucDot (u i) (u j)) ^ 2 := by
    have hRow : ∀ i : Fin M,
        ∑ j : Fin M, (eucDot (u i) (u j)) ^ 2 =
          (1 : ℝ) + ∑ j ∈ Finset.univ.erase i, (eucDot (u i) (u j)) ^ 2 := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ (fun j => (eucDot (u i) (u j)) ^ 2) (Finset.mem_univ i)]
      have hSelf : eucDot (u i) (u i) = 1 := hu i
      rw [hSelf, one_pow]
    calc
      ∑ i : Fin M, ∑ j : Fin M, (eucDot (u i) (u j)) ^ 2
          = ∑ i : Fin M, ((1 : ℝ) + ∑ j ∈ Finset.univ.erase i, (eucDot (u i) (u j)) ^ 2) :=
            Finset.sum_congr rfl fun i _ => hRow i
      _ = (∑ _i : Fin M, (1 : ℝ)) +
            ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, (eucDot (u i) (u j)) ^ 2 :=
            Finset.sum_add_distrib
      _ = (M : ℝ) + ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, (eucDot (u i) (u j)) ^ 2 := by simp
  have hOffDiag : (M : ℝ) * ((M : ℝ) - (d : ℝ)) / (d : ℝ) ≤
      ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, (eucDot (u i) (u j)) ^ 2 := by
    have hDiffEq : (M : ℝ) ^ 2 / (d : ℝ) - (M : ℝ) =
        (M : ℝ) * ((M : ℝ) - (d : ℝ)) / (d : ℝ) := by
      field_simp [hdPos.ne']
    linarith
  have hPair : ∃ i j : Fin M,
      i ≠ j ∧ ((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1)) ≤ (eucDot (u i) (u j)) ^ 2 := by
    by_contra hNone
    have hLess : ∀ i j : Fin M, i ≠ j →
        (eucDot (u i) (u j)) ^ 2 < ((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1)) :=
      fun i j hij => lt_of_not_ge fun hge => hNone ⟨i, j, hij, hge⟩
    have hRowLt : ∀ i : Fin M,
        ∑ j ∈ Finset.univ.erase i, (eucDot (u i) (u j)) ^ 2 < ((M : ℝ) - (d : ℝ)) / (d : ℝ) := by
      intro i
      have hNE : (Finset.univ.erase i).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        omega
      have hCard : ((Finset.univ.erase i).card : ℝ) = (M : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
          Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
      calc
        ∑ j ∈ Finset.univ.erase i, (eucDot (u i) (u j)) ^ 2
            < ∑ _j ∈ Finset.univ.erase i,
                ((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1)) :=
              Finset.sum_lt_sum_of_nonempty hNE
                (fun j hj => hLess i j (Finset.mem_erase.mp hj).1.symm)
        _ = ((M : ℝ) - 1) * (((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1))) := by
              rw [Finset.sum_const, nsmul_eq_mul, hCard]
        _ = ((M : ℝ) - (d : ℝ)) / (d : ℝ) := by
              field_simp [hdPos.ne', hM1Pos.ne']
    have hUnivNE : (Finset.univ : Finset (Fin M)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hAllLt :
        ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, (eucDot (u i) (u j)) ^ 2 <
          (M : ℝ) * (((M : ℝ) - (d : ℝ)) / (d : ℝ)) := by
      calc
        ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, (eucDot (u i) (u j)) ^ 2
            < ∑ _i : Fin M, ((M : ℝ) - (d : ℝ)) / (d : ℝ) :=
              Finset.sum_lt_sum_of_nonempty hUnivNE (fun i _ => hRowLt i)
        _ = (M : ℝ) * (((M : ℝ) - (d : ℝ)) / (d : ℝ)) := by
              simp [nsmul_eq_mul]
    have hTotalEq : (M : ℝ) + (M : ℝ) * (((M : ℝ) - (d : ℝ)) / (d : ℝ)) =
        (M : ℝ) ^ 2 / (d : ℝ) := by
      field_simp [hdPos.ne']
      ring
    linarith
  exact ⟨hGramGe, hOffDiag, hPair, hFloorPos⟩

/-! ## 5. Conditional `(3+1)`D Spacetime Viability Window & Reverse Broadcast-Locality Bounds -/

/-- Classical/Kepler radial effective potential `A / (2 * r ^ 2) - B / r ^ (d - 2)` in `d`
spatial dimensions (`d ≥ 3`, centrifugal barrier `A > 0`, coupling strength `B > 0`). -/
noncomputable def radialEffectivePotential (d : ℕ) (A B r : ℝ) : ℝ :=
  A / (2 * r ^ 2) - B / r ^ (d - 2)

/-- **Ehrenfest Radial-Potential Stability Dichotomy (`ehrenfestRadialStabilityDichotomy`,
P3 obstruction):**
For every centrifugal weight `0 < A` and attractive coupling `0 < B`:
1. **`d = 3` (unique strict global interior minimum):** `rStar = A / B > 0` minimizes
   `radialEffectivePotential 3 A B r` uniquely over `r ∈ (0, ∞)`;
2. **`d = 4` (no strict interior minimum):** for every `r₀ > 0`, some `r ≠ r₀` achieves
   `radialEffectivePotential 4 A B r ≤ radialEffectivePotential 4 A B r₀`;
3. **`5 ≤ d` (short-distance collapse):** `radialEffectivePotential d A B r` is unbounded below
   as `r → 0⁺`. -/
@[pillar P3 obstruction]
theorem ehrenfestRadialStabilityDichotomy
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    (0 < A / B ∧
     ∀ r : ℝ, 0 < r →
       radialEffectivePotential 3 A B (A / B) ≤ radialEffectivePotential 3 A B r ∧
       (r ≠ A / B → radialEffectivePotential 3 A B (A / B) < radialEffectivePotential 3 A B r)) ∧
    (∀ r₀ : ℝ, 0 < r₀ →
      ∃ r : ℝ, 0 < r ∧ r ≠ r₀ ∧
        radialEffectivePotential 4 A B r ≤ radialEffectivePotential 4 A B r₀) ∧
    (∀ d : ℕ, 5 ≤ d → ∀ M : ℝ, ∃ r : ℝ, 0 < r ∧ radialEffectivePotential d A B r < M) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨div_pos hA hB, ?_⟩
    intro r hr
    have hDiffId :
        radialEffectivePotential 3 A B r - radialEffectivePotential 3 A B (A / B) =
          (A - B * r) ^ 2 / (2 * A * r ^ 2) := by
      unfold radialEffectivePotential
      simp only [show (3 : ℕ) - 2 = 1 by rfl, pow_one]
      field_simp [hA.ne', hB.ne', hr.ne']
      ring
    have hNonneg : 0 ≤ radialEffectivePotential 3 A B r - radialEffectivePotential 3 A B (A / B) := by
      rw [hDiffId]
      positivity
    refine ⟨sub_nonneg.mp hNonneg, ?_⟩
    intro hNe
    have hNeNum : A - B * r ≠ 0 := by
      intro hZero
      apply hNe
      have : B * r = A := by linarith
      calc r = (B * r) / B := by field_simp [hB.ne']
        _ = A / B := by rw [this]
    have hPos : 0 < radialEffectivePotential 3 A B r - radialEffectivePotential 3 A B (A / B) := by
      rw [hDiffId]
      positivity
    linarith
  · intro r₀ hr₀
    by_cases hSign : 0 ≤ A / 2 - B
    · refine ⟨2 * r₀, by positivity, by linarith, ?_⟩
      unfold radialEffectivePotential
      simp only [show (4 : ℕ) - 2 = 2 by rfl]
      have hSub :
          (A / (2 * r₀ ^ 2) - B / r₀ ^ 2) - (A / (2 * (2 * r₀) ^ 2) - B / (2 * r₀) ^ 2) =
            3 * (A / 2 - B) / (4 * r₀ ^ 2) := by
        field_simp [hr₀.ne']
        ring
      have hDiffNonneg : 0 ≤ 3 * (A / 2 - B) / (4 * r₀ ^ 2) := by positivity
      linarith
    · refine ⟨r₀ / 2, by positivity, by linarith, ?_⟩
      unfold radialEffectivePotential
      simp only [show (4 : ℕ) - 2 = 2 by rfl]
      have hNeg : 0 < -(A / 2 - B) := by linarith
      have hSub :
          (A / (2 * r₀ ^ 2) - B / r₀ ^ 2) - (A / (2 * (r₀ / 2) ^ 2) - B / (r₀ / 2) ^ 2) =
            3 * (-(A / 2 - B)) / r₀ ^ 2 := by
        field_simp [hr₀.ne']
        ring
      have hDiffNonneg : 0 ≤ 3 * (-(A / 2 - B)) / r₀ ^ 2 := by positivity
      linarith
  · intro d hd M
    obtain ⟨k, hk⟩ := exists_nat_gt ((A / 2 + max (-M) 0 + 1) / B)
    let n : ℝ := (k : ℝ) + 2
    have hnGe2 : (2 : ℝ) ≤ n := by
      dsimp only [n]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hnPos : 0 < n := by linarith
    have hnGt : (A / 2 + max (-M) 0 + 1) / B < n := by
      dsimp only [n]
      linarith
    have hBN : A / 2 + max (-M) 0 + 1 < B * n := by
      have hMul := (div_lt_iff₀ hB).mp hnGt
      linarith
    refine ⟨1 / n, div_pos zero_lt_one hnPos, ?_⟩
    have hEqPot :
        radialEffectivePotential d A B (1 / n) = (A / 2) * n ^ 2 - B * n ^ (d - 2) := by
      unfold radialEffectivePotential
      rw [one_div, inv_pow, inv_pow, div_inv_eq_mul]
      field_simp [hnPos.ne']
    have hPowGe : n ^ 3 ≤ n ^ (d - 2) :=
      pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ n) (by omega : 3 ≤ d - 2)
    have hTermGe : B * n ^ 3 ≤ B * n ^ (d - 2) :=
      mul_le_mul_of_nonneg_left hPowGe hB.le
    have hLeFactor : (A / 2) * n ^ 2 - B * n ^ (d - 2) ≤ n ^ 2 * (A / 2 - B * n) := by
      have hFactor : (A / 2) * n ^ 2 - B * n ^ 3 = n ^ 2 * (A / 2 - B * n) := by ring
      linarith
    have hNegLin : A / 2 - B * n < -(max (-M) 0 + 1) := by linarith
    have hNegBase : A / 2 - B * n ≤ 0 := by
      have : 0 ≤ max (-M) 0 := le_max_right _ _
      linarith
    have hn2Ge1 : (1 : ℝ) ≤ n ^ 2 := by nlinarith
    have hProdLe : n ^ 2 * (A / 2 - B * n) ≤ 1 * (A / 2 - B * n) :=
      mul_le_mul_of_nonpos_right hn2Ge1 hNegBase
    have hNegToM : -(max (-M) 0 + 1) < M := by
      have : -M ≤ max (-M) 0 := le_max_left _ _
      linarith
    linarith

/-- **Conditional `(3+1)`D Spacetime Viability Window (`conditionalSpacetimeWindow3Plus1`,
P2 construction, `[conditional]`):**
Proves the arithmetic equivalence `(t = 1 ∧ d ≤ 3 ∧ 3 ≤ d) ↔ (d = 3 ∧ t = 1)` and specializes
`ehrenfestRadialStabilityDichotomy` to `d = 3` (which satisfies `Odd d ∧ 3 ≤ d`). The four
motivating physical boundary criteria (hyperbolic Cauchy well-posedness `t = 1`, Ehrenfest
bound-state stability `d ≤ 3`, non-planar multi-channel routing `3 ≤ d`, and odd-dimension
Huygens signaling `Odd d`) are external informal interpretations, not formalized in Lean;
derivation of initial low entropy or manifold emergence remains `[open]`. -/
@[pillar P2 construction]
theorem algebraicWindowEqThreeOne (d t : ℕ) :
    ((t = 1 ∧ d ≤ 3 ∧ 3 ≤ d) ↔ (d = 3 ∧ t = 1)) ∧
    (d = 3 ∧ t = 1 →
      (Odd d ∧ 3 ≤ d) ∧
      (∀ A B : ℝ, 0 < A → 0 < B → ∀ r : ℝ, 0 < r →
        radialEffectivePotential d A B (A / B) ≤ radialEffectivePotential d A B r)) := by
  constructor
  · constructor <;> intro h <;> omega
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨⟨1, rfl⟩, le_rfl⟩, ?_⟩
    intro A B hA hB r hr
    exact ((ehrenfestRadialStabilityDichotomy A B hA hB).1.2 r hr).1

/-- **Orthogonal Classical-Record Capacity Bound (`orthogonalRecordCapacityLeDim`, P1 obstruction,
refines `welchFrameLowerBound`):**
In `d`-dimensional Euclidean space (`1 ≤ d`), at most `d` unit states can support pairwise orthogonal
distinguishable records (`M ≤ d`). -/
@[pillar P1 obstruction, refines welchFrameLowerBound]
theorem orthogonalRecordCapacityLeDim {M d : ℕ} (hd : 1 ≤ d)
    (u : Fin M → Fin d → ℝ) (hu : ∀ i : Fin M, eucSqNorm (u i) = 1)
    (hOrth : ∀ i j : Fin M, i ≠ j → eucDot (u i) (u j) = 0) :
    M ≤ d := by
  by_contra hLe
  have hGt : d < M := by omega
  have hWelch := welchFrameLowerBound hd hGt u hu
  obtain ⟨i, j, hij, hLB⟩ := hWelch.2.2.1
  have hPos : 0 < ((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1)) := hWelch.2.2.2
  rw [hOrth i j hij, zero_pow (by norm_num)] at hLB
  linarith

/-- **Broadcast Redundancy Coherence Decay (`broadcastRedundancyCoherenceDecay`, P2 construction):**
Finite-dimensional Euclidean Bessel inequality and Archimedean decay over `Fin d → ℝ` (no quantum
channels, Hilbert-space operators, or commutators are formalized in the types):
1. **Symmetric Orthogonal-Mode Bessel Bound:** If a unit vector `s : Fin d → ℝ` (`eucSqNorm s = 1`)
   has equal inner products (`eucDot s (e k) = x`) with `K` orthonormal vectors `e : Fin K → Fin d → ℝ`,
   then `(K : ℝ) * x ^ 2 ≤ 1`;
2. **Explicit `1 / √K` Decay:** For every `ε > 0`, sufficiently large `K` forces
   `1 / Real.sqrt K < ε`;
3. **Archimedean Vanishing:** If `∀ K ≥ 1, (K : ℝ) * x ^ 2 ≤ 1`, then `x = 0`. -/
@[pillar P2 construction]
theorem besselBroadcastInnerProductDecay :
    (∀ {d K : ℕ} (s : Fin d → ℝ) (e : Fin K → Fin d → ℝ) (x : ℝ),
      eucSqNorm s = 1 →
      (∀ i j : Fin K, eucDot (e i) (e j) = if i = j then 1 else 0) →
      (∀ k : Fin K, eucDot s (e k) = x) →
      (K : ℝ) * x ^ 2 ≤ 1) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → 1 ≤ K → 1 / Real.sqrt (K : ℝ) < ε) ∧
    (∀ x : ℝ, (∀ K : ℕ, 1 ≤ K → (K : ℝ) * x ^ 2 ≤ 1) → x = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d K s e x hs hOrth hOverlap
    let diff : Fin d → ℝ := fun j => s j - ∑ k : Fin K, x * e k j
    have hDiffNonneg : 0 ≤ eucSqNorm diff := by
      unfold eucSqNorm eucDot
      exact Finset.sum_nonneg fun j _ => mul_self_nonneg (diff j)
    have hDiffExpand : eucSqNorm diff = 1 - (K : ℝ) * x ^ 2 := by
      have hCoord : ∀ j : Fin d,
          diff j * diff j =
            s j * s j - 2 * ∑ k : Fin K, x * (s j * e k j) +
              ∑ k : Fin K, ∑ l : Fin K, (x * x) * (e k j * e l j) := by
        intro j
        dsimp only [diff]
        have hSub :
            (s j - ∑ k : Fin K, x * e k j) * (s j - ∑ k : Fin K, x * e k j) =
              s j * s j - 2 * (s j * ∑ k : Fin K, x * e k j) +
                (∑ k : Fin K, x * e k j) * (∑ l : Fin K, x * e l j) := by ring
        rw [hSub, Finset.mul_sum, Finset.sum_mul_sum]
        congr 1
        · congr 1
          congr 1
          refine Finset.sum_congr rfl fun k _ => by ring
        · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      have hSqSum :
          eucSqNorm diff =
            eucSqNorm s - 2 * ∑ k : Fin K, x * eucDot s (e k) +
              ∑ k : Fin K, ∑ l : Fin K, (x * x) * eucDot (e k) (e l) := by
        unfold eucSqNorm eucDot
        calc ∑ j : Fin d, diff j * diff j
            = ∑ j : Fin d,
                (s j * s j - 2 * ∑ k : Fin K, x * (s j * e k j) +
                  ∑ k : Fin K, ∑ l : Fin K, (x * x) * (e k j * e l j)) :=
              Finset.sum_congr rfl fun j _ => hCoord j
          _ = (∑ j : Fin d, s j * s j) -
                2 * ∑ j : Fin d, ∑ k : Fin K, x * (s j * e k j) +
                ∑ j : Fin d, ∑ k : Fin K, ∑ l : Fin K, (x * x) * (e k j * e l j) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ = (∑ j : Fin d, s j * s j) -
                2 * ∑ k : Fin K, x * (∑ j : Fin d, s j * e k j) +
                ∑ k : Fin K, ∑ l : Fin K, (x * x) * (∑ j : Fin d, e k j * e l j) := by
              congr 1
              · congr 1
                congr 1
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l _ => by rw [← Finset.mul_sum]
      have hTerm2 : ∑ k : Fin K, x * eucDot s (e k) = (K : ℝ) * x ^ 2 := by
        calc ∑ k : Fin K, x * eucDot s (e k)
            = ∑ _k : Fin K, x * x := Finset.sum_congr rfl fun k _ => by rw [hOverlap k]
          _ = (K : ℝ) * x ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul, sq]
      have hTerm3 : ∑ k : Fin K, ∑ l : Fin K, (x * x) * eucDot (e k) (e l) = (K : ℝ) * x ^ 2 := by
        calc ∑ k : Fin K, ∑ l : Fin K, (x * x) * eucDot (e k) (e l)
            = ∑ k : Fin K, ∑ l : Fin K, (x * x) * (if k = l then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hOrth k l]
          _ = ∑ _k : Fin K, x * x := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp
          _ = (K : ℝ) * x ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul, sq]
      rw [hSqSum, hs, hTerm2, hTerm3]
      ring
    linarith
  · intro ε hEps
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / ε ^ 2)
    refine ⟨max K₀ 1, fun K hK _ => ?_⟩
    have hKReal : 1 / ε ^ 2 < (K : ℝ) := lt_of_lt_of_le hK₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hK))
    have hKPos : (0 : ℝ) < (K : ℝ) := lt_trans (div_pos zero_lt_one (sq_pos_of_pos hEps)) hKReal
    have hInvSq : 1 < ε ^ 2 * (K : ℝ) := by
      have := mul_lt_mul_of_pos_right hKReal (sq_pos_of_pos hEps)
      have hEq : 1 / ε ^ 2 * ε ^ 2 = 1 := by field_simp [hEps.ne']
      linarith
    have hSqrtLt : 1 < ε * Real.sqrt (K : ℝ) := by
      have hProdPos : 0 ≤ ε * Real.sqrt (K : ℝ) := mul_nonneg hEps.le (Real.sqrt_nonneg _)
      have hSqLt : (1 : ℝ) ^ 2 < (ε * Real.sqrt (K : ℝ)) ^ 2 := by
        rw [one_pow, mul_pow, Real.sq_sqrt hKPos.le]
        exact hInvSq
      nlinarith
    exact (div_lt_iff₀ (Real.sqrt_pos.mpr hKPos)).mpr hSqrtLt
  · intro x hAll
    by_contra hx
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / x ^ 2)
    have hKPos : 1 ≤ K := by
      by_contra hZero
      have hK0 : K = 0 := by omega
      rw [hK0, Nat.cast_zero] at hK
      have : 0 < 1 / x ^ 2 := div_pos zero_lt_one hx2
      linarith
    have hBound := hAll K hKPos
    have hMul : 1 < (K : ℝ) * x ^ 2 := by
      have := mul_lt_mul_of_pos_right hK hx2
      have hEq : 1 / x ^ 2 * x ^ 2 = 1 := by field_simp [hx]
      linarith
    linarith


/-- Compatibility alias for `algebraicWindowEqThreeOne` (former name `conditionalSpacetimeWindow3Plus1`). -/
abbrev conditionalSpacetimeWindow3Plus1 := @algebraicWindowEqThreeOne

/-- Compatibility alias for `besselBroadcastInnerProductDecay` (former name `broadcastRedundancyCoherenceDecay`). -/
abbrev broadcastRedundancyCoherenceDecay := @besselBroadcastInnerProductDecay


end Dao.Analysis.Geometry.EuclideanProjection
