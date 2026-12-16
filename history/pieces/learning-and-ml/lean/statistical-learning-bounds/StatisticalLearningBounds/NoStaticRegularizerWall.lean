import StatisticalLearningBounds.ImplicitBias
import RealDynamics.FrobeniusResidual
import Mathlib.Tactic

/-!
# No-Static-Regularizer Walls (`StatisticalLearningBounds.NoStaticRegularizerWall`)

Formalizes three impossibility results showing that implicit bias of gradient-based training
cannot in general be reduced to minimization of a static regularizer `R : W → ℝ`:

1. **Razin–Cohen `2 × 2` Matrix Completion Norm-Divergence Wall:**
   On `Fin 2 → Fin 2 → ℝ` with `mcLoss W = (W 0 0)^2 + (W 0 1 - 1)^2 + (W 1 0 - 1)^2`:
   - `mc_interpolant_never_rank_one`: every exact interpolant (`mcLoss W = 0`) has
     `det2 W = -1 ≠ 0` and cannot factor as a rank-1 outer product `u ⊗ v`.
   - `razin_cohen_rank1_loss_vanishes_norm_diverges`: along the rank-1 path
     `rankOnePath ε = ![![ε, 1], ![1, 1 / ε]]` (`ε > 0`), `det2 (rankOnePath ε) = 0`,
     `mcLoss (rankOnePath ε) = ε ^ 2 → 0` as `ε → 0⁺`, while `frobNorm (rankOnePath ε)` and
     every Frobenius-coercive `R` diverge to `+∞` as `ε → 0⁺`.
   - `no_coercive_static_regularizer_explains_rank1_limit`: no Frobenius-coercive static
     regularizer `R` bounded above on Frobenius-bounded sets is minimized along `rankOnePath ε`
     (neither on loss sublevels nor under `mcLoss W + lam * R W` for `lam > 0`).

2. **Path-Dependent Non-Representability Wall:**
   - `no_static_regularizer_for_path_dependent_choice`: joined directly to
     `ImplicitBias.off_span_init_defeats_min_norm`, when initialization-dependent GD endpoints
     converge to distinct interpolants on `{w | Interpolates x y w}`, no static regularizer `R`
     with a unique minimizer on that feasible set explains all GD endpoints.
   - `witness_gd_path_dependent_no_unique_regularizer`: concrete witness on
     `x 0 = ![2, 1], y 0 = 2`.

3. **Cyclic Choice Non-Representability Wall:**
   - `cyclic_choice_refutes_any_static_regularizer`: if a selection rule `C : Set W → W → Prop`
     exhibits a finite choice cycle across feasible sets, NO static regularizer `R : W → ℝ`
     (even without uniqueness or coercivity) can represent `C` via argmin.
-/

namespace StatisticalLearningBounds.NoStaticRegularizerWall

open PassThrough StatisticalLearningBounds.ImplicitBias ConstructiveSynthesis.SGDTracking
  ProbabilisticLearning.UpdatesKeepFree
open scoped BigOperators
open Classical

/-! ## 1. Razin–Cohen 2×2 Matrix Completion Norm-Divergence Wall -/

/-- Observation loss on the three observed entries `(0, 0) ↦ 0`, `(0, 1) ↦ 1`, `(1, 0) ↦ 1`
of a `2 × 2` matrix completion problem. -/
def mcLoss (W : Fin 2 → Fin 2 → ℝ) : ℝ :=
  (W 0 0) ^ 2 + (W 0 1 - 1) ^ 2 + (W 1 0 - 1) ^ 2

/-- Determinant of a `2 × 2` matrix `W : Fin 2 → Fin 2 → ℝ`. -/
def det2 (W : Fin 2 → Fin 2 → ℝ) : ℝ :=
  W 0 0 * W 1 1 - W 0 1 * W 1 0

/-- Coercivity with respect to squared Frobenius norm: for every threshold `B`, `B < R W`
once `frobSqNorm W` is at least some `M`. -/
def IsFrobCoercive {d : ℕ} (R : (Fin d → Fin d → ℝ) → ℝ) : Prop :=
  ∀ B : ℝ, ∃ M : ℝ, ∀ W : Fin d → Fin d → ℝ, M ≤ frobSqNorm W → B < R W

/-- Rank-1 outer-product path `W(ε) = ![ε, 1] ⊗ ![1, 1 / ε]` approaching zero observation loss
as `ε → 0⁺`. -/
noncomputable def rankOnePath (ε : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![ε, 1], ![1, 1 / ε]]

/-- Characterization of exact interpolants for `mcLoss`. -/
theorem mcLoss_eq_zero_iff (W : Fin 2 → Fin 2 → ℝ) :
    mcLoss W = 0 ↔ W 0 0 = 0 ∧ W 0 1 = 1 ∧ W 1 0 = 1 := by
  unfold mcLoss
  constructor
  · intro h
    have h0 : 0 ≤ (W 0 0) ^ 2 := sq_nonneg _
    have h1 : 0 ≤ (W 0 1 - 1) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (W 1 0 - 1) ^ 2 := sq_nonneg _
    have hs0 : (W 0 0) ^ 2 = 0 := by linarith
    have hs1 : (W 0 1 - 1) ^ 2 = 0 := by linarith
    have hs2 : (W 1 0 - 1) ^ 2 = 0 := by linarith
    refine ⟨sq_eq_zero_iff.mp hs0, sub_eq_zero.mp (sq_eq_zero_iff.mp hs1),
      sub_eq_zero.mp (sq_eq_zero_iff.mp hs2)⟩
  · rintro ⟨h0, h1, h2⟩
    rw [h0, h1, h2]
    norm_num

/-- Every `2 × 2` outer product `fun i j => u i * v j` has determinant `0`. -/
theorem det2_outer_product (u v : Fin 2 → ℝ) :
    det2 (fun i j => u i * v j) = 0 := by
  unfold det2
  ring

/-- **Exact Interpolants Are Never Rank-1 (`mc_interpolant_never_rank_one`):**
Every exact interpolant (`mcLoss W = 0`) has `det2 W = -1 ≠ 0` (full rank 2) and therefore
cannot factor as an outer product `u ⊗ v`. -/
theorem mc_interpolant_never_rank_one (W : Fin 2 → Fin 2 → ℝ) (hZero : mcLoss W = 0) :
    det2 W = -1 ∧ det2 W ≠ 0 ∧ ¬ ∃ u v : Fin 2 → ℝ, W = fun i j => u i * v j := by
  obtain ⟨h00, h01, h10⟩ := (mcLoss_eq_zero_iff W).mp hZero
  have hDet : det2 W = -1 := by
    unfold det2
    rw [h00, h01, h10]
    ring
  refine ⟨hDet, ?_, ?_⟩
  · rw [hDet]
    norm_num
  · rintro ⟨u, v, rfl⟩
    rw [det2_outer_product u v] at hDet
    norm_num at hDet

/-- For `ε ≠ 0`, `rankOnePath ε` factors as the outer product `![ε, 1] ⊗ ![1, 1 / ε]`. -/
theorem rankOnePath_outer_product {ε : ℝ} (hε : ε ≠ 0) :
    rankOnePath ε = fun i j => (![ε, 1] : Fin 2 → ℝ) i * (![1, 1 / ε] : Fin 2 → ℝ) j := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [rankOnePath, hε]

/-- For `ε ≠ 0`, `rankOnePath ε` has determinant `0`. -/
theorem det2_rankOnePath {ε : ℝ} (hε : ε ≠ 0) :
    det2 (rankOnePath ε) = 0 := by
  rw [rankOnePath_outer_product hε]
  exact det2_outer_product _ _

/-- Exact observation loss along `rankOnePath ε` equals `ε ^ 2`. -/
theorem mcLoss_rankOnePath (ε : ℝ) :
    mcLoss (rankOnePath ε) = ε ^ 2 := by
  unfold mcLoss rankOnePath
  simp

/-- Exact squared Frobenius norm along `rankOnePath ε`. -/
theorem frobSqNorm_rankOnePath (ε : ℝ) :
    frobSqNorm (rankOnePath ε) = ε ^ 2 + 2 + (1 / ε) ^ 2 := by
  unfold frobSqNorm matRow eucSqNorm eucDot rankOnePath
  simp [Fin.sum_univ_two, one_div]
  ring

/-- Lower bound `(1 / ε) ^ 2 ≤ frobSqNorm (rankOnePath ε)`. -/
theorem inv_sq_le_frobSqNorm_rankOnePath (ε : ℝ) :
    (1 / ε) ^ 2 ≤ frobSqNorm (rankOnePath ε) := by
  rw [frobSqNorm_rankOnePath]
  linarith [sq_nonneg ε]

/-- Lower bound `1 / ε ≤ frobNorm (rankOnePath ε)` for `ε > 0`. -/
theorem inv_le_frobNorm_rankOnePath {ε : ℝ} (hε : 0 < ε) :
    1 / ε ≤ frobNorm (rankOnePath ε) := by
  have hInv : 0 ≤ 1 / ε := div_nonneg zero_le_one hε.le
  rw [← Real.sqrt_sq hInv]
  exact Real.sqrt_le_sqrt (inv_sq_le_frobSqNorm_rankOnePath ε)

/-- **Razin–Cohen Rank-1 Loss Vanishes While Norm Diverges
(`razin_cohen_rank1_loss_vanishes_norm_diverges`):**
Every exact interpolant has `det2 W = -1 ≠ 0`, whereas `rankOnePath ε` (`ε > 0`) factors as an
outer product with `det2 = 0` and `mcLoss (rankOnePath ε) = ε ^ 2 → 0` as `ε → 0⁺`, while
`frobNorm (rankOnePath ε)` and every Frobenius-coercive function `R` diverge to `+∞`. -/
theorem razin_cohen_rank1_loss_vanishes_norm_diverges :
    (∀ W : Fin 2 → Fin 2 → ℝ, mcLoss W = 0 → det2 W = -1 ∧ det2 W ≠ 0) ∧
    (∀ ε : ℝ, 0 < ε →
      (∃ u v : Fin 2 → ℝ, rankOnePath ε = fun i j => u i * v j) ∧
      det2 (rankOnePath ε) = 0 ∧
      mcLoss (rankOnePath ε) = ε ^ 2) ∧
    Filter.Tendsto (fun ε : ℝ => mcLoss (rankOnePath ε))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
    Filter.Tendsto (fun ε : ℝ => frobNorm (rankOnePath ε))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) Filter.atTop ∧
    (∀ R : (Fin 2 → Fin 2 → ℝ) → ℝ, IsFrobCoercive R →
      Filter.Tendsto (fun ε : ℝ => R (rankOnePath ε))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) Filter.atTop) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro W hW
    have h := mc_interpolant_never_rank_one W hW
    exact ⟨h.1, h.2.1⟩
  · intro ε hε
    exact ⟨⟨![ε, 1], ![1, 1 / ε], rankOnePath_outer_product hε.ne'⟩,
      det2_rankOnePath hε.ne', mcLoss_rankOnePath ε⟩
  · have hPow :
        Filter.Tendsto (fun ε : ℝ => ε ^ 2) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((0 : ℝ) ^ 2)) :=
      continuousWithinAt_id.pow 2
    simpa [mcLoss_rankOnePath] using hPow
  · refine Filter.tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa [one_div] using inv_le_frobNorm_rankOnePath hε
  · intro R hCoercive
    rw [Filter.tendsto_atTop]
    intro B
    obtain ⟨M, hM⟩ := hCoercive B
    have hInv : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), max M 1 ≤ ε⁻¹ :=
      Filter.tendsto_atTop.mp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)) (max M 1)
    filter_upwards [hInv] with ε hεInv
    have hGeOne : 1 ≤ ε⁻¹ := le_trans (le_max_right M 1) hεInv
    have hSq : max M 1 ≤ (ε⁻¹) ^ 2 := by nlinarith
    have hFrob : M ≤ frobSqNorm (rankOnePath ε) := by
      have h1 : (1 / ε) ^ 2 ≤ frobSqNorm (rankOnePath ε) := inv_sq_le_frobSqNorm_rankOnePath ε
      rw [one_div] at h1
      exact le_trans (le_max_left M 1) (le_trans hSq h1)
    exact (hM (rankOnePath ε) hFrob).le

/-- **No Coercive Static Regularizer Explains the Rank-1 Limit
(`no_coercive_static_regularizer_explains_rank1_limit`):**
For every Frobenius-coercive regularizer `R` bounded above on Frobenius-bounded sets, there is an
exact interpolant `W₀` (`mcLoss W₀ = 0`) and `δ > 0` such that `R W₀ < R (rankOnePath ε)` for all
`0 < ε < δ`. Hence `R` cannot be minimized along `rankOnePath ε`, neither on loss sublevels nor
in penalized ERM `mcLoss W + lam * R W` (`lam > 0`). -/
theorem no_coercive_static_regularizer_explains_rank1_limit
    (R : (Fin 2 → Fin 2 → ℝ) → ℝ)
    (hCoercive : IsFrobCoercive R)
    (hBounded : ∀ C : ℝ, ∃ B : ℝ, ∀ W : Fin 2 → Fin 2 → ℝ, frobSqNorm W ≤ C → R W ≤ B) :
    (∃ W₀ : Fin 2 → Fin 2 → ℝ, mcLoss W₀ = 0 ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
        mcLoss W₀ ≤ mcLoss (rankOnePath ε) ∧ R W₀ < R (rankOnePath ε)) ∧
    (¬ ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
      ∀ W : Fin 2 → Fin 2 → ℝ, mcLoss W ≤ mcLoss (rankOnePath ε) → R (rankOnePath ε) ≤ R W) ∧
    (∀ lam : ℝ, 0 < lam →
      ¬ ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
        ∀ W : Fin 2 → Fin 2 → ℝ,
          mcLoss (rankOnePath ε) + lam * R (rankOnePath ε) ≤ mcLoss W + lam * R W) := by
  let W₀ : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]
  have hLossW₀ : mcLoss W₀ = 0 := by
    unfold mcLoss
    simp [W₀]
  have hFrobW₀ : frobSqNorm W₀ = 2 := by
    unfold frobSqNorm matRow eucSqNorm eucDot
    simp [W₀, Fin.sum_univ_two]
    norm_num
  obtain ⟨B, hB⟩ := hBounded 2
  have hRW₀ : R W₀ ≤ B := hB W₀ (by rw [hFrobW₀])
  obtain ⟨M, hM⟩ := hCoercive B
  let K : ℝ := max M 1
  have hKPos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let δ : ℝ := 1 / K
  have hδPos : 0 < δ := div_pos zero_lt_one hKPos
  have hWitness : ∀ ε : ℝ, 0 < ε → ε < δ →
      mcLoss W₀ ≤ mcLoss (rankOnePath ε) ∧ R W₀ < R (rankOnePath ε) := by
    intro ε hεPos hεLt
    refine ⟨?_, ?_⟩
    · rw [hLossW₀, mcLoss_rankOnePath]
      exact sq_nonneg ε
    · have hMul : ε * K < 1 := (lt_div_iff₀ hKPos).mp hεLt
      have hKLt : K < 1 / ε := (lt_div_iff₀ hεPos).mpr (by linarith)
      have hKGeOne : 1 ≤ K := le_max_right M 1
      have hKSq : K ≤ (1 / ε) ^ 2 := by nlinarith
      have hFrob : M ≤ frobSqNorm (rankOnePath ε) :=
        le_trans (le_max_left M 1) (le_trans hKSq (inv_sq_le_frobSqNorm_rankOnePath ε))
      exact lt_of_le_of_lt hRW₀ (hM (rankOnePath ε) hFrob)
  refine ⟨⟨W₀, hLossW₀, δ, hδPos, hWitness⟩, ?_, ?_⟩
  · intro hMin
    obtain ⟨ε, hεPos, hεLt, hLe⟩ := hMin δ hδPos
    obtain ⟨hLossLe, hRLt⟩ := hWitness ε hεPos hεLt
    linarith [hLe W₀ hLossLe]
  · intro lam hlam hMin
    obtain ⟨ε, hεPos, hεLt, hLe⟩ := hMin δ hδPos
    obtain ⟨_, hRLt⟩ := hWitness ε hεPos hεLt
    have hW0 := hLe W₀
    rw [hLossW₀, mcLoss_rankOnePath, zero_add] at hW0
    nlinarith [sq_nonneg ε]

/-! ## 2. Path-Dependent & Cyclic Non-Representability Walls -/

/-- `w` minimizes static regularizer `R` on feasible set `S`. -/
def IsArgminOn {W : Type*} (R : W → ℝ) (S : Set W) (w : W) : Prop :=
  w ∈ S ∧ ∀ u ∈ S, R w ≤ R u

/-- Selection rule `C : Set W → W → Prop` is represented by static regularizer `R` via argmin
when `C S w ↔ IsArgminOn R S w` for every feasible set `S` and candidate `w`. -/
def RepresentsViaArgmin {W : Type*} (C : Set W → W → Prop) (R : W → ℝ) : Prop :=
  ∀ S : Set W, ∀ w : W, C S w ↔ IsArgminOn R S w

/-- Any exact linear interpolant is a fixed point of full-batch least-squares gradient descent. -/
theorem gdIter_eq_self_of_interpolates {m d : ℕ}
    (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ) (η : ℝ) {w : Fin d → ℝ}
    (hInterp : Interpolates x y w) :
    ∀ t : ℕ, gdIter x y η w t = w := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    change gdStep x y η (gdIter x y η w t) = w
    rw [ih]
    unfold gdStep lsGrad
    have hSum : (∑ i : Fin m, (eucDot (x i) w - y i) • x i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hInterp i, sub_self, zero_smul]
    rw [hSum, smul_zero, smul_zero, sub_zero]

/-- **Path-Dependent Non-Representability Wall (`no_static_regularizer_for_path_dependent_choice`):**
Joined to `ImplicitBias.off_span_init_defeats_min_norm`: when GD starting from `w₀ = w_par + w_perp`
(with nonzero `w_perp` orthogonal to feature vectors `range x`) converges to an interpolant `wEnd`,
`off_span_init_defeats_min_norm` keeps `wEnd` separated from any feature-span interpolant `wStar`
(`wEnd ≠ wStar`). Thus no static regularizer `R` with a unique minimizer on
`{w | Interpolates x y w}` can explain both GD endpoints `wStar` and `wEnd`. -/
theorem no_static_regularizer_for_path_dependent_choice {m d : ℕ}
    (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ) (η : ℝ)
    {wStar w₀ w_par w_perp wEnd : Fin d → ℝ}
    (hInterpStar : Interpolates x y wStar)
    (hStarSpan : wStar ∈ Submodule.span ℝ (Set.range x))
    (hDecomp : w₀ = w_par + w_perp)
    (hParSpan : w_par ∈ Submodule.span ℝ (Set.range x))
    (hPerpOrth : IsOrthogonalTo (Set.range x) w_perp)
    (hPerpNe : w_perp ≠ 0)
    (hInterpEnd : Interpolates x y wEnd)
    (hConvEnd : Filter.Tendsto (fun t : ℕ => eucNorm (gdIter x y η w₀ t - wEnd))
      Filter.atTop (nhds 0))
    (R : (Fin d → ℝ) → ℝ)
    (hUnique : ∀ w₁ w₂ : Fin d → ℝ,
      IsArgminOn R {w | Interpolates x y w} w₁ →
      IsArgminOn R {w | Interpolates x y w} w₂ → w₁ = w₂) :
    wEnd ≠ wStar ∧
    ¬ ((∀ w : Fin d → ℝ, Interpolates x y w → R wStar ≤ R w) ∧
       (∀ w : Fin d → ℝ, Interpolates x y w → R wEnd ≤ R w)) := by
  have hWallD := off_span_init_defeats_min_norm x y η hDecomp hParSpan hPerpOrth hPerpNe hStarSpan
  have hNe : wEnd ≠ wStar := by
    intro hEq
    rw [hEq] at hConvEnd
    exact hWallD.2.2.2 hConvEnd
  refine ⟨hNe, ?_⟩
  rintro ⟨hMinStar, hMinEnd⟩
  have hArgStar : IsArgminOn R {w | Interpolates x y w} wStar := ⟨hInterpStar, hMinStar⟩
  have hArgEnd : IsArgminOn R {w | Interpolates x y w} wEnd := ⟨hInterpEnd, hMinEnd⟩
  exact hNe (hUnique wEnd wStar hArgEnd hArgStar)

/-- Concrete witness on `x 0 = ![2, 1], y 0 = 2`: `wStar = ![4/5, 2/5]` (feature-span endpoint)
and `w₀ = wStar + ![1, -2]` (off-span initialization) are both exact GD fixed points and
interpolants, so no static regularizer with unique minimizer on `{w | Interpolates x y w}`
explains both endpoints. -/
theorem witness_gd_path_dependent_no_unique_regularizer (η : ℝ) :
    let x : Fin 1 → Fin 2 → ℝ := fun _ => ![2, 1]
    let y : Fin 1 → ℝ := fun _ => 2
    let wStar : Fin 2 → ℝ := ![4 / 5, 2 / 5]
    let w_perp : Fin 2 → ℝ := ![1, -2]
    let w₀ : Fin 2 → ℝ := wStar + w_perp
    Interpolates x y w₀ ∧
    w₀ ≠ wStar ∧
    ∀ R : (Fin 2 → ℝ) → ℝ,
      (∀ w₁ w₂ : Fin 2 → ℝ,
        IsArgminOn R {w | Interpolates x y w} w₁ →
        IsArgminOn R {w | Interpolates x y w} w₂ → w₁ = w₂) →
      ¬ ((∀ w : Fin 2 → ℝ, Interpolates x y w → R wStar ≤ R w) ∧
         (∀ w : Fin 2 → ℝ, Interpolates x y w → R w₀ ≤ R w)) := by
  intro x y wStar w_perp w₀
  have hW := witness_2_1_gram_cocoercive
  have hInterpStar : Interpolates x y wStar := hW.1
  have hStarSpan : wStar ∈ Submodule.span ℝ (Set.range x) := hW.2.1
  have hPerpOrth : IsOrthogonalTo (Set.range x) w_perp := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    norm_num [x, w_perp, eucDot, Fin.sum_univ_two]
  have hPerpNe : w_perp ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [w_perp] at h0
  have hInterp0 : Interpolates x y w₀ := by
    intro i
    dsimp only [w₀]
    rw [eucDot_add_right, hInterpStar i, eucDot_comm (x i) w_perp, hPerpOrth (x i) ⟨i, rfl⟩,
      add_zero]
  have hConv0 : Filter.Tendsto (fun t : ℕ => eucNorm (gdIter x y η w₀ t - w₀))
      Filter.atTop (nhds 0) := by
    have hConst : (fun t : ℕ => eucNorm (gdIter x y η w₀ t - w₀)) = fun _ => 0 := by
      funext t
      rw [gdIter_eq_self_of_interpolates x y η hInterp0 t, sub_self, eucNorm_zero]
    rw [hConst]
    exact tendsto_const_nhds
  have hWallD := off_span_init_defeats_min_norm x y η rfl hStarSpan hPerpOrth hPerpNe hStarSpan
  have hNe : w₀ ≠ wStar := by
    intro hEq
    have hDist := hWallD.2.2.1 0
    change eucNorm w_perp ≤ eucNorm (w₀ - wStar) at hDist
    rw [hEq, sub_self, eucNorm_zero] at hDist
    linarith [hWallD.1]
  refine ⟨hInterp0, hNe, fun R hUnique => ?_⟩
  exact (no_static_regularizer_for_path_dependent_choice x y η
    hInterpStar hStarSpan rfl hStarSpan hPerpOrth hPerpNe hInterp0 hConv0 R hUnique).2

/-- If `R` represents `C` via argmin, selecting `x` while rejecting feasible `y ∈ S` forces
the strict inequality `R x < R y` (without assuming uniqueness or coercivity). -/
theorem strict_preference_of_choice_exclusion {W : Type*}
    (C : Set W → W → Prop) (R : W → ℝ) (hRep : RepresentsViaArgmin C R)
    {S : Set W} {x y : W}
    (hCx : C S x) (hyS : y ∈ S) (hNotCy : ¬ C S y) :
    R x < R y := by
  have hx : IsArgminOn R S x := (hRep S x).mp hCx
  by_contra hNotLt
  have hyx : R y ≤ R x := not_lt.mp hNotLt
  have hy : IsArgminOn R S y := ⟨hyS, fun u hu => le_trans hyx (hx.2 u hu)⟩
  exact hNotCy ((hRep S y).mpr hy)

/-- Any finite strict cycle `f k < f (k + 1)` on `Fin (n + 1)` is impossible in `ℝ`. -/
theorem strict_cycle_absurd {n : ℕ} (f : Fin (n + 1) → ℝ)
    (hCycle : ∀ k : Fin (n + 1), f k < f (k + 1)) : False := by
  let e : Fin (n + 1) ≃ Fin (n + 1) :=
    ⟨fun k => k + 1, fun k => k - 1, fun k => add_sub_cancel_right k 1,
      fun k => sub_add_cancel k 1⟩
  have hLt : ∑ k : Fin (n + 1), f k < ∑ k : Fin (n + 1), f (e k) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => hCycle k
  have hEq : ∑ k : Fin (n + 1), f (e k) = ∑ k : Fin (n + 1), f k :=
    e.sum_comp f
  linarith

/-- **Cyclic Choice Refutes Any Static Regularizer (`cyclic_choice_refutes_any_static_regularizer`):**
If a selection rule `C : Set W → W → Prop` exhibits a choice cycle of length `n + 1` across
feasible sets `S : Fin (n + 1) → Set W` (at step `k`, `x k` is chosen on `S k` while feasible
`x (k + 1) ∈ S k` is rejected), then NO static regularizer `R : W → ℝ` — even without
uniqueness or coercivity — can represent `C` via argmin. -/
theorem cyclic_choice_refutes_any_static_regularizer {W : Type*}
    (C : Set W → W → Prop) {n : ℕ} (S : Fin (n + 1) → Set W) (x : Fin (n + 1) → W)
    (hCycle : ∀ k : Fin (n + 1), C (S k) (x k) ∧ x (k + 1) ∈ S k ∧ ¬ C (S k) (x (k + 1))) :
    ¬ ∃ R : W → ℝ, RepresentsViaArgmin C R := by
  rintro ⟨R, hRep⟩
  refine strict_cycle_absurd (fun k => R (x k)) fun k => ?_
  obtain ⟨hCk, hIn, hNotC⟩ := hCycle k
  exact strict_preference_of_choice_exclusion C R hRep hCk hIn hNotC

/-- Two-set overlapping choice reversal (e.g. Sen's `α` violation) is a length-2 cycle refuting
any static argmin regularizer `R : W → ℝ`. -/
theorem overlapping_choice_cycle_refutes_static_regularizer {W : Type*}
    (C : Set W → W → Prop) {S₁ S₂ : Set W} {x y : W}
    (h1x : C S₁ x) (hy1 : y ∈ S₁) (h1Noty : ¬ C S₁ y)
    (h2y : C S₂ y) (hx2 : x ∈ S₂) (h2Notx : ¬ C S₂ x) :
    ¬ ∃ R : W → ℝ, RepresentsViaArgmin C R := by
  rintro ⟨R, hRep⟩
  have hxy : R x < R y := strict_preference_of_choice_exclusion C R hRep h1x hy1 h1Noty
  have hyx : R y < R x := strict_preference_of_choice_exclusion C R hRep h2y hx2 h2Notx
  linarith

end StatisticalLearningBounds.NoStaticRegularizerWall
