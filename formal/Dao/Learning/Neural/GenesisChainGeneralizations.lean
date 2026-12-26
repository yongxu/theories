import Dao.Learning.Neural.NonlinearSpectralDiscovery
import Mathlib.Tactic

/-!
# Generalized Multilinear Moment Ladder: Arbitrary Order `k` and `O(d)` Rotation Invariance

Generalizes the bilinear/cubic moment separation in `Dao.Learning.Neural.NonlinearSpectralDiscovery`
to arbitrary interaction order `k : ℕ` and arbitrary orthogonal rotation `Q ∈ O(d)`:
1. **Arbitrary-order `k` rotated multilinear cross-moment (`orderKMultilinearMoment`):** proves
   exact `O(d)` orthogonal equivariance (`orderKMomentOrthogonalInvariant`), exact recovery of
   co-rotated `k`-way multilinear interactions on `rotateLaw Q (hypercubeRademacherLaw d)` when
   queried at the rotated target tuple `u`, exact vanishing on every unaligned rotated basis
   tuple (`image jdx ≠ image idx`) and every mismatched order (`m ≠ k`), and exact parity
   blindness to every `(k + 1)`-way multilinear interaction (`orderKPlusOneOddParityBlind`).
2. **Sharp distinction from mean-subtracted Stein/Hermite operators:** proves explicitly
   (`orderTwoMomentNonZeroOnConstantRepeated`) that `orderKMultilinearMoment` is a raw
   multilinear cross-moment (on rotated Rademacher laws, a rotated Walsh-Fourier coefficient),
   NOT a mean-subtracted Stein/Hermite operator like `NonlinearSpectralDiscovery.secondOrderStein`,
   since it equals `1 ≠ 0` on the constant function `f = 1` with repeated direction `![e₀, e₀]`.
3. **Coupled order-`d` recovery vs. exponential Le Cam sample floor
   (`rotatedOrderDRecoveryWithLeCamFloor`):** pairs exact degree-`d` rotated multilinear recovery
   and odd-parity blindness on `hypercubeRademacherLaw d` with the matching `Ω(2 ^ (d - 1))`
   exponential Le Cam sample lower bound (`degreeDHypercubeLeCamSampleFloor`) on the SAME
   dimension `d` and hypercube law.

**Main theorem.** `orderKMomentOrthogonalInvariant`: for every order `k`, dimension `d`, and
orthogonal matrix `Q ∈ O(d)`, `orderKMultilinearMoment` is strictly invariant under simultaneous
orthogonal rotation of the sampling law, target observable, and query directions.

**Main theorem.** `orderKPlusOneOddParityBlind`: on ANY sign-symmetric law `SymmetricLaw Ω d`
and for EVERY `k : ℕ`, every order-`k` multilinear cross-moment vanishes identically on every
`(k + 1)`-way multilinear interaction (`= 0`).

**Main theorem.** `orderKMomentRecoversRotatedMultilinear`: for any `k ≤ d`, any injective
`k`-tuple `idx : Fin k ↪ Fin d`, and any orthogonal rotation `Q ∈ O(d)`, `orderKMultilinearMoment`
on `rotateLaw Q (hypercubeRademacherLaw d)` recovers the exact coupling `γ` when queried at
`v = u`, vanishes on every other rotated basis `k`-tuple (`image jdx ≠ image idx`), vanishes on
every mismatched order `m ≠ k` rotated basis tuple, and vanishes on every `(k + 1)`-way
interaction.

**Main theorem.** `orderTwoMomentNonZeroOnConstantRepeated`: witnesses that on repeated
directions `![e₀, e₀]` with `f = 1`, `orderKMultilinearMoment` evaluates to `1 ≠ 0`, distinguishing
raw multilinear cross-moments from mean-subtracted Stein/Hermite tensors.

**Main theorem.** `rotatedOrderDRecoveryWithLeCamFloor`: couples exact full-degree-`d` rotated
multilinear recovery and degree-`(d + 1)` parity blindness on `rotateLaw Q (hypercubeRademacherLaw d)`
with the matching `Ω(2 ^ (d - 1))` Le Cam sample floor on `hypercubeRademacherLaw d`.

## Source -> Transformation -> Cost Ledger and Honest Scope

- **Sources:** co-rotated `d`-dimensional Rademacher sampling `rotateLaw Q (hypercubeRademacherLaw d)`
  and explicit query tuple `v : Fin k → Fin d → ℝ`.
- **Transformation:** `O(d)`-equivariant order-`k` multilinear cross-moment evaluation extracts
  rotated Walsh-Fourier coefficients on co-rotated hypercube laws while blinding odd-parity
  `(k + 1)`-way interactions.
- **Costs and honest limits (anti-playhouse note):**
  - Unlike `NonlinearSpectralDiscovery.secondOrderStein` (a `d × d` matrix whose eigendecomposition
    discovers unknown orthogonal directions without enumerating basis pairs), `orderKMultilinearMoment`
    is a **scalar query evaluation**: recovering an unknown rotated `k`-tuple `u` from it still
    requires querying `u` or searching the `Q`-aligned basis menu of size `C(d, k)`.
  - Rotating the target `u` and the hypercube law `L` by the **same** `Q` is essential (on an
    unrotated hypercube, a 45°-rotated 2-way interaction `(x₀² - x₁²)/2` vanishes identically).
  - Climbing order `k` up to `d` hits the exponential `Ω(2 ^ (d - 1))` Le Cam sample floor.
  - Strictly foundational learning theory (`Q14-Mechanism`); does not alter alignment walls for
    decoupled bearers or claim empirical closure of unprompted concept genesis.
-/

namespace Dao.Learning.Neural.GenesisChainGeneralizations

open scoped BigOperators Topology
open Dao.Analysis.Geometry.BaseNorm
open Dao.Analysis.Geometry.EuclideanProjection
open Dao.Learning.Neural.NonlinearSpectralDiscovery

/-! ## 1. Arbitrary-Order `k` Multilinear Interactions and Rotation-Invariant Cross-Moment -/

/-- General order-`k` multilinear interaction `γ * ∏ r : Fin k, ⟨u r, x⟩`. -/
def multilinearInteraction {d k : ℕ} (γ : ℝ) (u : Fin k → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  γ * ∏ r : Fin k, eucDot (u r) x

/-- Order-`k` multilinear cross-moment (on rotated Rademacher laws, a rotated Walsh-Fourier
coefficient) of scalar observable `f` along query directions `v : Fin k → Fin d → ℝ` under
sign-symmetric law `L`. Distinct from mean-subtracted Stein/Hermite tensors on repeated
directions (see `orderTwoMomentNonZeroOnConstantRepeated`). -/
def orderKMultilinearMoment {Ω : Type} [Fintype Ω] {d k : ℕ}
    (L : SymmetricLaw Ω d) (f : (Fin d → ℝ) → ℝ) (v : Fin k → Fin d → ℝ) : ℝ :=
  expectScalar L (fun x => f x * ∏ r : Fin k, eucDot (v r) x)

private theorem eucDotNegRight {d : ℕ} (u x : Fin d → ℝ) :
    eucDot u (-x) = -eucDot u x := by
  unfold eucDot
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.neg_apply]
  ring

private theorem multilinearInteractionNeg {d k : ℕ} (γ : ℝ) (u : Fin k → Fin d → ℝ) (x : Fin d → ℝ) :
    multilinearInteraction γ u (-x) = (-1 : ℝ) ^ k * multilinearInteraction γ u x := by
  unfold multilinearInteraction
  have hProd : (∏ r : Fin k, eucDot (u r) (-x)) = (-1 : ℝ) ^ k * ∏ r : Fin k, eucDot (u r) x := by
    have hTerm : ∀ r : Fin k, eucDot (u r) (-x) = (-1 : ℝ) * eucDot (u r) x := fun r => by
      rw [eucDotNegRight]; ring
    simp only [hTerm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hProd]
  ring

/-- **Exact `O(d)` Orthogonal Rotation Invariance for ALL Orders `k`
(`orderKMomentOrthogonalInvariant`):**
simultaneously rotating the sampling law by `Q ∈ O(d)`, pre-composing the observable by `Qᵀ`,
and rotating all `k` query directions by `Q` leaves `orderKMultilinearMoment` identically equal. -/
theorem orderKMomentOrthogonalInvariant {Ω : Type} [Fintype Ω] {d k : ℕ}
    {Q : Fin d → Fin d → ℝ} (hQ : IsOrthogonal Q)
    (L : SymmetricLaw Ω d) (f : (Fin d → ℝ) → ℝ) (v : Fin k → Fin d → ℝ) :
    orderKMultilinearMoment (rotateLaw Q L) (fun x => f (matVec (matTranspose Q) x))
      (fun r => matVec Q (v r)) =
    orderKMultilinearMoment L f v := by
  unfold orderKMultilinearMoment expectScalar rotateLaw
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hBack : matVec (matTranspose Q) (matVec Q (L.sample ω)) = L.sample ω :=
    isOrthogonalTransposeLeft hQ (L.sample ω)
  have hProd : (∏ r : Fin k, eucDot (matVec Q (v r)) (matVec Q (L.sample ω))) =
      ∏ r : Fin k, eucDot (v r) (L.sample ω) :=
    Finset.prod_congr rfl fun r _ => isOrthogonalPreservesEucDot hQ (v r) (L.sample ω)
  dsimp only
  rw [hBack, hProd]

/-- **General Order-`k` vs. Order-`(k+1)` Parity Blindness (`orderKPlusOneOddParityBlind`):**
on ANY sign-symmetric law `SymmetricLaw Ω d` and for EVERY `k : ℕ`, the order-`k` multilinear
cross-moment vanishes identically (`= 0`) on EVERY `(k + 1)`-way multilinear interaction. -/
theorem orderKPlusOneOddParityBlind {Ω : Type} [Fintype Ω] {d k : ℕ}
    (L : SymmetricLaw Ω d) (γ : ℝ)
    (u : Fin (k + 1) → Fin d → ℝ) (v : Fin k → Fin d → ℝ) :
    orderKMultilinearMoment L (multilinearInteraction γ u) v = 0 := by
  unfold orderKMultilinearMoment
  refine expectScalarEqZeroOfOdd L _ fun x => ?_
  dsimp only
  have hU := multilinearInteractionNeg γ u x
  have hV : (∏ r : Fin k, eucDot (v r) (-x)) = (-1 : ℝ) ^ k * ∏ r : Fin k, eucDot (v r) x := by
    have hTerm : ∀ r : Fin k, eucDot (v r) (-x) = (-1 : ℝ) * eucDot (v r) x := fun r => by
      rw [eucDotNegRight]; ring
    simp only [hTerm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hSign : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k = -1 := by
    rw [← pow_add]
    have hOdd : (k + 1) + k = 2 * k + 1 := by omega
    rw [hOdd, pow_succ, pow_mul]
    norm_num
  rw [hU, hV]
  calc
    ((-1 : ℝ) ^ (k + 1) * multilinearInteraction γ u x) *
        ((-1 : ℝ) ^ k * ∏ r : Fin k, eucDot (v r) x)
        = ((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k) *
            (multilinearInteraction γ u x * ∏ r : Fin k, eucDot (v r) x) := by ring
    _ = -(multilinearInteraction γ u x * ∏ r : Fin k, eucDot (v r) x) := by rw [hSign]; ring

/-! ## 2. General `d`-Dimensional Hypercube Rademacher Law and Exact Rotated Order-`k` Recovery -/

/-- Standard basis vector `e_i ∈ ℝ^d`. -/
def stdBasis {d : ℕ} (i : Fin d) : Fin d → ℝ :=
  fun j => if j = i then 1 else 0

theorem eucDotStdBasis {d : ℕ} (i : Fin d) (x : Fin d → ℝ) :
    eucDot (stdBasis i) x = x i := by
  unfold eucDot stdBasis
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hNe
    simp [hNe]
  · intro hAbs
    exact False.elim (hAbs (Finset.mem_univ i))

/-- Uniform bipolar Rademacher `SymmetricLaw` on `{±1}^d` for arbitrary dimension `d : ℕ`. -/
noncomputable def hypercubeRademacherLaw (d : ℕ) : SymmetricLaw (Fin d → Bool) d where
  sample ω i := if ω i then 1 else -1
  weight _ := (1 / 2 : ℝ) ^ d
  inv ω i := !(ω i)
  weightNonneg _ := by positivity
  weightSum := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    rw [one_div_pow]
    have hPos : ((2 : ℝ) ^ d) ≠ 0 := by positivity
    push_cast
    field_simp [hPos]
  invInvol ω := by funext i; cases h : ω i <;> simp [h]
  weightInv _ := rfl
  sampleInv ω := by
    funext i
    simp only [Pi.neg_apply]
    cases h : ω i <;> norm_num [h]

/-- Parity exponent product over a subset `S : Finset (Fin d)` of hypercube coordinates. -/
private theorem rademacherFinsetProdZero {d : ℕ} {S : Finset (Fin d)} (hNe : S.Nonempty) :
    expectScalar (hypercubeRademacherLaw d)
      (fun x => ∏ i ∈ S, x i) = 0 := by
  obtain ⟨i₀, hi₀⟩ := hNe
  let flip : (Fin d → Bool) ≃ (Fin d → Bool) :=
    { toFun := fun ω j => if j = i₀ then !(ω j) else ω j
      invFun := fun ω j => if j = i₀ then !(ω j) else ω j
      left_inv := fun ω => by funext j; by_cases h : j = i₀ <;> simp [h]
      right_inv := fun ω => by funext j; by_cases h : j = i₀ <;> simp [h] }
  have hComp :
      ∑ ω : Fin d → Bool, (1 / 2 : ℝ) ^ d * ∏ i ∈ S, (if (flip ω) i then (1 : ℝ) else -1) =
        ∑ ω : Fin d → Bool, (1 / 2 : ℝ) ^ d * ∏ i ∈ S, (if ω i then (1 : ℝ) else -1) :=
    Equiv.sum_comp flip (fun ω => (1 / 2 : ℝ) ^ d * ∏ i ∈ S, (if ω i then (1 : ℝ) else -1))
  have hNeg :
      ∑ ω : Fin d → Bool, (1 / 2 : ℝ) ^ d * ∏ i ∈ S, (if (flip ω) i then (1 : ℝ) else -1) =
        -(∑ ω : Fin d → Bool, (1 / 2 : ℝ) ^ d * ∏ i ∈ S, (if ω i then (1 : ℝ) else -1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hProdSplit :
        (∏ i ∈ S, (if (flip ω) i then (1 : ℝ) else -1)) =
          -(∏ i ∈ S, (if ω i then (1 : ℝ) else -1)) := by
      rw [← Finset.mul_prod_erase S _ hi₀, ← Finset.mul_prod_erase S _ hi₀]
      have hRest :
          (∏ i ∈ S.erase i₀, (if (flip ω) i then (1 : ℝ) else -1)) =
            ∏ i ∈ S.erase i₀, (if ω i then (1 : ℝ) else -1) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hNe' : j ≠ i₀ := Finset.ne_of_mem_erase hj
        simp [flip, hNe']
      rw [hRest]
      have hFlip0 : (if (flip ω) i₀ then (1 : ℝ) else -1) = -(if ω i₀ then (1 : ℝ) else -1) := by
        change (if (if i₀ = i₀ then !(ω i₀) else ω i₀) then (1 : ℝ) else -1) =
          -(if ω i₀ then (1 : ℝ) else -1)
        rw [if_pos rfl]
        cases ω i₀ <;> norm_num
      rw [hFlip0]
      ring
    rw [hProdSplit]
    ring
  unfold expectScalar hypercubeRademacherLaw
  dsimp only
  linarith

/-- Product of two subset-products on `{±1}^d` collapses to the symmetric difference `symmDiff S T`:
equal subsets integrate to `1`, unequal subsets integrate to `0`. -/
private theorem rademacherSubsetProdExpect {d : ℕ} (S T : Finset (Fin d)) :
    expectScalar (hypercubeRademacherLaw d)
      (fun x => (∏ i ∈ S, x i) * (∏ j ∈ T, x j)) =
    if S = T then 1 else 0 := by
  have hSq : ∀ (ω : Fin d → Bool) (i : Fin d),
      ((hypercubeRademacherLaw d).sample ω i) * ((hypercubeRademacherLaw d).sample ω i) = 1 := by
    intro ω i
    simp only [hypercubeRademacherLaw]
    cases ω i <;> norm_num
  have hCombine : ∀ ω : Fin d → Bool,
      (∏ i ∈ S, (hypercubeRademacherLaw d).sample ω i) *
        (∏ j ∈ T, (hypercubeRademacherLaw d).sample ω j) =
      ∏ i ∈ symmDiff S T, (hypercubeRademacherLaw d).sample ω i := by
    intro ω
    let f : Fin d → ℝ := (hypercubeRademacherLaw d).sample ω
    have hS : ∏ i ∈ S, f i = (∏ i ∈ S \ T, f i) * (∏ i ∈ S ∩ T, f i) := by
      rw [← Finset.prod_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
    have hT : ∏ i ∈ T, f i = (∏ i ∈ T \ S, f i) * (∏ i ∈ T ∩ S, f i) := by
      rw [← Finset.prod_union (Finset.disjoint_sdiff_inter T S), Finset.sdiff_union_inter]
    have hInterOne : (∏ i ∈ S ∩ T, f i) * (∏ i ∈ T ∩ S, f i) = 1 := by
      rw [Finset.inter_comm T S, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => hSq ω i
    have hSymm : ∏ i ∈ symmDiff S T, f i = (∏ i ∈ S \ T, f i) * (∏ i ∈ T \ S, f i) := by
      rw [symmDiff_def, Finset.sup_eq_union]
      exact Finset.prod_union (Finset.disjoint_left.mpr fun i hi1 hi2 =>
        (Finset.mem_sdiff.mp hi1).2 (Finset.mem_sdiff.mp hi2).1)
    rw [hS, hT, hSymm]
    calc
      ((∏ i ∈ S \ T, f i) * ∏ i ∈ S ∩ T, f i) * ((∏ i ∈ T \ S, f i) * ∏ i ∈ T ∩ S, f i)
          = ((∏ i ∈ S \ T, f i) * ∏ i ∈ T \ S, f i) *
              ((∏ i ∈ S ∩ T, f i) * ∏ i ∈ T ∩ S, f i) := by ring
      _ = (∏ i ∈ S \ T, f i) * ∏ i ∈ T \ S, f i := by rw [hInterOne, mul_one]
  have hExpEq :
      expectScalar (hypercubeRademacherLaw d) (fun x => (∏ i ∈ S, x i) * (∏ j ∈ T, x j)) =
      expectScalar (hypercubeRademacherLaw d) (fun x => ∏ i ∈ symmDiff S T, x i) := by
    unfold expectScalar
    exact Finset.sum_congr rfl fun ω _ => by dsimp only; rw [hCombine ω]
  rw [hExpEq]
  by_cases hEq : S = T
  · subst hEq
    simp only [↓reduceIte, symmDiff_self, Finset.bot_eq_empty, Finset.prod_empty]
    unfold expectScalar
    simpa [mul_one] using (hypercubeRademacherLaw d).weightSum
  · simp only [hEq, ↓reduceIte]
    have hNe : (symmDiff S T).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hEmp
      exact hEq (symmDiff_eq_bot.mp (hEmp.trans Finset.bot_eq_empty.symm))
    exact rademacherFinsetProdZero hNe

/-- **Arbitrary Order-`k` Rotation-Invariant Multilinear Cross-Moment Recovery vs. Nuisance &
Order-`(k+1)` Blindness (`orderKMomentRecoversRotatedMultilinear`):**
for ANY dimension `d`, ANY order `k`, ANY orthogonal rotation `Q ∈ O(d)`, and ANY injective
`k`-tuple `idx : Fin k ↪ Fin d` giving rotated orthonormal directions `u r := Q (e_{idx r})`:
1. `orderKMultilinearMoment` on the co-rotated law `rotateLaw Q (hypercubeRademacherLaw d)`
   recovers the exact coupling `γ` when queried at `v = u`;
2. for ANY injective rotated basis query `jdx : Fin k ↪ Fin d` with distinct coordinate support
   (`Finset.image idx univ ≠ Finset.image jdx univ`), the order-`k` moment is identically `0`;
3. for ANY mismatched order `m ≠ k` injective rotated basis query `jdx : Fin m ↪ Fin d`,
   the order-`m` moment is identically `0`;
4. for ANY `(k + 1)`-way multilinear interaction, the order-`k` moment is identically `0`. -/
theorem orderKMomentRecoversRotatedMultilinear {d k : ℕ}
    {Q : Fin d → Fin d → ℝ} (hQ : IsOrthogonal Q)
    (γ : ℝ) (idx : Fin k ↪ Fin d) :
    let Lrot := rotateLaw Q (hypercubeRademacherLaw d)
    let u : Fin k → Fin d → ℝ := fun r => matVec Q (stdBasis (idx r))
    orderKMultilinearMoment Lrot (multilinearInteraction γ u) u = γ ∧
    (∀ (jdx : Fin k ↪ Fin d),
      Finset.image idx Finset.univ ≠ Finset.image jdx Finset.univ →
      orderKMultilinearMoment Lrot (multilinearInteraction γ u)
        (fun r => matVec Q (stdBasis (jdx r))) = 0) ∧
    (∀ (m : ℕ) (jdx : Fin m ↪ Fin d), m ≠ k →
      orderKMultilinearMoment Lrot (multilinearInteraction γ u)
        (fun r => matVec Q (stdBasis (jdx r))) = 0) ∧
    (∀ (γNext : ℝ) (uNext : Fin (k + 1) → Fin d → ℝ) (v : Fin k → Fin d → ℝ),
      orderKMultilinearMoment Lrot (multilinearInteraction γNext uNext) v = 0) := by
  intro Lrot u
  have hUnrot : ∀ (m : ℕ) (jdx : Fin m ↪ Fin d),
      orderKMultilinearMoment Lrot (multilinearInteraction γ u)
        (fun r => matVec Q (stdBasis (jdx r))) =
      γ * expectScalar (hypercubeRademacherLaw d)
        (fun x => (∏ i ∈ Finset.image idx Finset.univ, x i) *
                  (∏ j ∈ Finset.image jdx Finset.univ, x j)) := by
    intro m jdx
    have hTargetRot : ∀ x : Fin d → ℝ,
        multilinearInteraction γ u x =
          multilinearInteraction γ (fun r => stdBasis (idx r)) (matVec (matTranspose Q) x) := by
      intro x
      unfold multilinearInteraction
      congr 1
      refine Finset.prod_congr rfl fun r _ => ?_
      have h1 : eucDot (matVec Q (stdBasis (idx r))) x =
          eucDot (stdBasis (idx r)) (matVec (matTranspose Q) x) := by
        have := isOrthogonalPreservesEucDot hQ (stdBasis (idx r)) (matVec (matTranspose Q) x)
        rw [isOrthogonalTransposeRight hQ] at this
        exact this
      exact h1
    have hEq1 :
        orderKMultilinearMoment Lrot (multilinearInteraction γ u)
          (fun r => matVec Q (stdBasis (jdx r))) =
        orderKMultilinearMoment (hypercubeRademacherLaw d)
          (multilinearInteraction γ (fun r => stdBasis (idx r)))
          (fun r => stdBasis (jdx r)) := by
      have hFun : multilinearInteraction γ u =
          fun x => multilinearInteraction γ (fun r => stdBasis (idx r)) (matVec (matTranspose Q) x) :=
        funext hTargetRot
      rw [hFun]
      exact orderKMomentOrthogonalInvariant hQ (hypercubeRademacherLaw d)
        (multilinearInteraction γ (fun r => stdBasis (idx r))) (fun r => stdBasis (jdx r))
    rw [hEq1]
    unfold orderKMultilinearMoment expectScalar multilinearInteraction
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hP1 : (∏ r : Fin k, eucDot (stdBasis (idx r)) ((hypercubeRademacherLaw d).sample ω)) =
        ∏ i ∈ Finset.image idx Finset.univ, (hypercubeRademacherLaw d).sample ω i := by
      rw [Finset.prod_image (fun a _ b _ h => idx.injective h)]
      exact Finset.prod_congr rfl fun r _ => eucDotStdBasis (idx r) _
    have hP2 : (∏ r : Fin m, eucDot (stdBasis (jdx r)) ((hypercubeRademacherLaw d).sample ω)) =
        ∏ j ∈ Finset.image jdx Finset.univ, (hypercubeRademacherLaw d).sample ω j := by
      rw [Finset.prod_image (fun a _ b _ h => jdx.injective h)]
      exact Finset.prod_congr rfl fun r _ => eucDotStdBasis (jdx r) _
    dsimp only
    rw [hP1, hP2]
    ring
  refine ⟨?_, ?_, ?_, fun γNext uNext v => orderKPlusOneOddParityBlind Lrot γNext uNext v⟩
  · rw [hUnrot k idx, rademacherSubsetProdExpect]
    simp
  · intro jdx hNe
    rw [hUnrot k jdx, rademacherSubsetProdExpect]
    simp [hNe]
  · intro m jdx hNe
    rw [hUnrot m jdx, rademacherSubsetProdExpect]
    have hImgNe : Finset.image idx Finset.univ ≠ Finset.image jdx Finset.univ := by
      intro hEq
      have hCard := congrArg Finset.card hEq
      rw [Finset.card_image_of_injective _ idx.injective,
          Finset.card_image_of_injective _ jdx.injective,
          Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hCard
      exact hNe hCard.symm
    simp [hImgNe]

/-! ## 3. Distinction from Mean-Subtracted Stein Tensors and Coupled Degree-`d` Sample Floor -/

/-- **Raw Moment vs. Stein/Hermite Sharpness (`orderTwoMomentNonZeroOnConstantRepeated`):**
on the 2-dimensional hypercube Rademacher law, evaluating `orderKMultilinearMoment` at `f = 1`
with repeated query direction `![e₀, e₀]` gives `1 ≠ 0` (confirming it is a raw multilinear
cross-moment rather than a mean-subtracted Stein/Hermite tensor). -/
theorem orderTwoMomentNonZeroOnConstantRepeated :
    orderKMultilinearMoment (hypercubeRademacherLaw 2) (fun _ => (1 : ℝ))
      (fun _ : Fin 2 => stdBasis (0 : Fin 2)) = 1 := by
  unfold orderKMultilinearMoment expectScalar
  have hTerm : ∀ ω : Fin 2 → Bool,
      (hypercubeRademacherLaw 2).weight ω *
        ((1 : ℝ) * ∏ _r : Fin 2, eucDot (stdBasis (0 : Fin 2)) ((hypercubeRademacherLaw 2).sample ω)) =
      (hypercubeRademacherLaw 2).weight ω := by
    intro ω
    have hDot : eucDot (stdBasis (0 : Fin 2)) ((hypercubeRademacherLaw 2).sample ω) =
        (hypercubeRademacherLaw 2).sample ω 0 := eucDotStdBasis 0 _
    have hSq : ((hypercubeRademacherLaw 2).sample ω 0) ^ 2 = 1 := by
      simp only [hypercubeRademacherLaw]
      cases ω 0 <;> norm_num
    simp only [hDot, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hSq, mul_one]
  rw [Finset.sum_congr rfl fun ω _ => hTerm ω]
  exact (hypercubeRademacherLaw 2).weightSum

/-- **Coupled Degree-`d` Rotated Recovery vs. Exponential Le Cam Sample Floor
(`rotatedOrderDRecoveryWithLeCamFloor`):**
on the same dimension `d ≥ 1` and `hypercubeRademacherLaw d`, exact full-degree-`d` rotated
multilinear recovery and degree-`(d + 1)` parity blindness are paired directly with the matching
`Ω(2 ^ (d - 1))` exponential Le Cam sample floor (`degreeDHypercubeLeCamSampleFloor`). -/
theorem rotatedOrderDRecoveryWithLeCamFloor
    {d : ℕ} (hd : 1 ≤ d) {Q : Fin d → Fin d → ℝ} (hQ : IsOrthogonal Q) (γ : ℝ)
    (obs : Finset (Fin d → Bool)) (hCard : obs.card < 2 ^ (d - 1))
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε : ε ≤ 1) :
    let Lrot := rotateLaw Q (hypercubeRademacherLaw d)
    let u : Fin d → Fin d → ℝ := fun r => matVec Q (stdBasis r)
    orderKMultilinearMoment Lrot (multilinearInteraction γ u) u = γ ∧
    (∀ (m : ℕ) (jdx : Fin m ↪ Fin d), m ≠ d →
      orderKMultilinearMoment Lrot (multilinearInteraction γ u)
        (fun r => matVec Q (stdBasis (jdx r))) = 0) ∧
    (∀ (γNext : ℝ) (uNext : Fin (d + 1) → Fin d → ℝ) (v : Fin d → Fin d → ℝ),
      orderKMultilinearMoment Lrot (multilinearInteraction γNext uNext) v = 0) ∧
    HypercubeLeCamFloorWitness d obs δ ε := by
  intro Lrot u
  have hRec := orderKMomentRecoversRotatedMultilinear hQ γ (Function.Embedding.refl (Fin d))
  have hLeCam := degreeDHypercubeLeCamSampleFloor hd obs hCard hδ0 hδ1 hε
  exact ⟨hRec.1, hRec.2.2.1, hRec.2.2.2, hLeCam⟩

end Dao.Learning.Neural.GenesisChainGeneralizations
