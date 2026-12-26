import Dao.Core.Kernel.Observation
import Dao.Analysis.Geometry.EuclideanProjection
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Finite-Dimensional Subspace Non-Concentration, Deletion Resilience & Iterative Residual Coverage

**Main theorem.** `nonConcentratedImpliesFrameLowerBound`: any weighted unit-bounded direction family `(η, α)`-nonconcentrated near every hyperplane obeys the uniform frame lower bound `frameEnergy F v ≥ (α * η ^ 2) * ‖v‖₂²` for every unknown direction `v : Fin d → ℝ`.

Finite-dimensional Euclidean counterpart of Bourgain-type / radial projection non-concentration
estimates (adapted to bounded linear sensor families over `Fin d → ℝ`, without requiring Hausdorff
dimension or Furstenberg set machinery):

1. **Hyperplane Non-Concentration ↔ Frame Spectral Lower Bound:**
   - `nonConcentratedImpliesFrameLowerBound`: any weighted unit-bounded direction family
     `(η, α)`-nonconcentrated near every hyperplane `v⊥` obeys the frame spectral lower bound
     `frameEnergy F v ≥ (α * η ^ 2) * ‖v‖₂²` for EVERY unknown direction `v : Fin d → ℝ`.
   - `frameLowerBoundImpliesNonConcentrated`: conversely (Paley–Zygmund / reverse Markov on
     unit-bounded directions), `FrameLowerBound F γ` implies `HyperplaneNonConcentrated F η
     ((γ - η ^ 2) / (1 - η ^ 2))` for every `0 ≤ η` with `η ^ 2 < 1`.
   - `existsDirAchievingFrameFloor`: without any preset target menu, every unknown direction `v`
     is seen by at least one positively weighted direction `i` with `|⟨dir i, v⟩| ≥ √γ ‖v‖₂`.
   - `subspaceShellConcentrationWall`: converse wall — if every direction lies within distance `δ`
     of an orthogonal projection `P`, then EVERY `v ∈ ker P` has `|⟨dir i, v⟩| ≤ δ ‖v‖₂` and
     `frameEnergy F v ≤ δ ^ 2 ‖v‖₂²` independently of roster size `M` (100% blind at `δ = 0`).
2. **Anti-`k`-Deletion / Capture Resilience & Three-Way Separation:**
   - `deletionResilientFrameBound` & `existsSurvivingDirAfterDeletions`: deleting ANY subset `S`
     of at most `k` directions (each of weight `≤ wMax`) retains residual frame energy
     `≥ (γ - k * wMax) ‖v‖₂²` and guarantees a surviving direction `i ∉ S` whenever `k * wMax < γ`.
   - `deletionResilienceThreeWayWitness`: sharp 2D separation between (a) 4 homogeneous copies
     (0 energy on `e₁`), (b) minimal 2-direction orthogonal basis (covers all `v`, but 1 deletion
     creates a 100% blind direction), and (c) redundant 4-direction tight frame (survives ANY
     1 deletion with explicit uniform floor `1/4`).
3. **Two-Stage & Iterated `r`-Stage Residual (Spherical Radial) Non-Concentration:**
   - `twoStageResidualNonConcCoversAll`: Stage-1 orthogonal projection `P₁` combined with Stage-2
     directions whose **residuals** `u - P₁ u` onto `ker P₁` satisfy `KernelResidualNonConcentrated`
     guarantees full ambient coverage `min 1 γ₂ * ‖v‖₂²`.
   - `twoStageAmbientNonCollinearYetKernelBlindWitness`: 3D counterexample where Stage-2 directions
     span a 2D ambient plane (`0 < frameEnergy` on both `e₀` and `e₁`) yet their residuals onto
     `ker P₁` collapse to a 1D line, leaving `e₂` 100% blind to both stages.
   - `iteratedResidualChainCoversAll`: inductive `r`-stage orthogonal compression chain preserving
     full coverage when the final kernel residuals remain non-concentrated.
4. **Affine Vantage-Point Separation (Linear Counterpart of Radial Projection):**
   - `radialVantageSeparation` vs. `coplanarVantageBlindDisplacement`: affinely non-concentrated
     vantage points guarantee linear inner-product separation `⟨x_i - x̄, y₁ - y₂⟩ ≠ 0` for EVERY
     `y₁ ≠ y₂`, whereas coplanar vantage points yield identical squared-distance differences on
     every orthogonal displacement (linear/squared-distance counterpart, not spherical normalized
     radial projection `(y - x_i)/‖y - x_i‖`).

## Source -> Transformation -> Cost Ledger and Honest Scope

- **Sources:** weighted unit-bounded direction family `F : WeightedDirFamily M d`, quantitative
  non-concentration parameters `(η, α)` or frame floor `γ`, and (for resilience) weight cap `wMax`.
- **Transformation:** averaging squared inner products converts global non-concentration into an
  existential (`∃ i`) detection guarantee for every unknown direction `v`, without any threat menu.
- **Costs and honest limits:**
  - Non-concentration requires genuine geometric spread across dimensions (redundancy `M > d` is
    necessary to survive `k ≥ 1` deletions without blinding).
  - Existential coverage (`∃ i`) does NOT specify how an aggregator selects `i` under noise or
    majority voting, nor does positive frame energy prevent adversarial 0-dimensional collisions
    in a single fixed projection kernel.

Contract:
- Domain-free Rank-1 substrate (`Dao.Analysis.Geometry`).
-/

namespace Dao.Analysis.Geometry.SubspaceNonConcentration

open scoped BigOperators
open Dao.Analysis.Geometry.EuclideanProjection

/-! ## 1. Weighted Directional Families, Hyperplane Non-Concentration & Frame Lower Bounds -/

/-- A finite family of `M` unit-bounded directions in `Fin d → ℝ` carrying probability weights. -/
structure WeightedDirFamily (M d : ℕ) where
  dir : Fin M → Fin d → ℝ
  weight : Fin M → ℝ
  weightNonneg : ∀ i, 0 ≤ weight i
  weightSum : ∑ i : Fin M, weight i = 1
  dirNormLe : ∀ i, eucSqNorm (dir i) ≤ 1

/-- Weighted second-moment (frame) energy of `F` along direction `v`. -/
def frameEnergy {M d : ℕ} (F : WeightedDirFamily M d) (v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin M, F.weight i * (eucDot (F.dir i) v) ^ 2

theorem frameEnergyNonneg {M d : ℕ} (F : WeightedDirFamily M d) (v : Fin d → ℝ) :
    0 ≤ frameEnergy F v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (F.weightNonneg i) (sq_nonneg _)

theorem frameEnergySmul {M d : ℕ} (F : WeightedDirFamily M d) (c : ℝ) (v : Fin d → ℝ) :
    frameEnergy F (c • v) = c ^ 2 * frameEnergy F v := by
  unfold frameEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eucDotSmulRight, mul_pow]
  ring

theorem frameEnergyLeEucSqNorm {M d : ℕ} (F : WeightedDirFamily M d) (v : Fin d → ℝ) :
    frameEnergy F v ≤ eucSqNorm v := by
  unfold frameEnergy
  calc
    ∑ i : Fin M, F.weight i * (eucDot (F.dir i) v) ^ 2
        ≤ ∑ i : Fin M, F.weight i * eucSqNorm v := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hcs := eucDotSqLeMulEucSqNorm (F.dir i) v
          have hle : (eucDot (F.dir i) v) ^ 2 ≤ eucSqNorm v := by
            nlinarith [F.dirNormLe i, eucSqNormNonneg v]
          exact mul_le_mul_of_nonneg_left hle (F.weightNonneg i)
    _ = (∑ i : Fin M, F.weight i) * eucSqNorm v := (Finset.sum_mul _ _ _).symm
    _ = eucSqNorm v := by rw [F.weightSum, one_mul]

/-- **Quantitative Hyperplane Non-Concentration:**
for every unit vector `v`, the directions staying at least `η` away from the hyperplane `v⊥`
carry total weight at least `α`. -/
def HyperplaneNonConcentrated {M d : ℕ} (F : WeightedDirFamily M d) (η α : ℝ) : Prop :=
  ∀ v : Fin d → ℝ, eucSqNorm v = 1 →
    α ≤ ∑ i ∈ Finset.univ.filter (fun i => η ≤ |eucDot (F.dir i) v|), F.weight i

/-- **Uniform Frame Spectral Lower Bound:**
`∑ i, w_i ⟨u_i, v⟩² ≥ γ ‖v‖₂²` for every `v : Fin d → ℝ`. -/
def FrameLowerBound {M d : ℕ} (F : WeightedDirFamily M d) (γ : ℝ) : Prop :=
  ∀ v : Fin d → ℝ, γ * eucSqNorm v ≤ frameEnergy F v

/-- **Hyperplane Non-Concentration Implies Frame Lower Bound:**
quantitative `(η, α)`-nonconcentration yields a uniform frame lower bound `γ = α * η ^ 2`
for EVERY vector `v : Fin d → ℝ` (no threat menu required). -/
theorem nonConcentratedImpliesFrameLowerBound {M d : ℕ} (F : WeightedDirFamily M d)
    {η α : ℝ} (hη : 0 ≤ η) (hNC : HyperplaneNonConcentrated F η α) :
    FrameLowerBound F (α * η ^ 2) := by
  intro v
  by_cases hv : v = 0
  · subst hv
    simp [frameEnergy, eucSqNormZero, eucDotZeroRight]
  · have hPos : 0 < eucNorm v := eucNormPosOfNeZero hv
    have hNe : eucNorm v ≠ 0 := ne_of_gt hPos
    let u : Fin d → ℝ := (eucNorm v)⁻¹ • v
    have huSq : eucSqNorm u = 1 := by
      unfold u
      rw [eucSqNormSmul, ← eucNormSq v]
      field_simp [hNe]
    have hUnit : α * η ^ 2 ≤ frameEnergy F u := by
      let S := Finset.univ.filter (fun i => η ≤ |eucDot (F.dir i) u|)
      have hSub : ∑ i ∈ S, F.weight i * (eucDot (F.dir i) u) ^ 2 ≤ frameEnergy F u := by
        unfold frameEnergy
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun i _ _ => mul_nonneg (F.weightNonneg i) (sq_nonneg _)
      have hTerm : ∑ i ∈ S, F.weight i * η ^ 2 ≤
          ∑ i ∈ S, F.weight i * (eucDot (F.dir i) u) ^ 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hGe : η ≤ |eucDot (F.dir i) u| := (Finset.mem_filter.mp hi).2
        have hSq : η ^ 2 ≤ (eucDot (F.dir i) u) ^ 2 := by
          have h1 : η ^ 2 ≤ |eucDot (F.dir i) u| ^ 2 := by
            nlinarith [abs_nonneg (eucDot (F.dir i) u)]
          simpa [sq_abs] using h1
        exact mul_le_mul_of_nonneg_left hSq (F.weightNonneg i)
      have hMass : α ≤ ∑ i ∈ S, F.weight i := hNC u huSq
      have hFactor : α * η ^ 2 ≤ ∑ i ∈ S, F.weight i * η ^ 2 := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hMass (sq_nonneg η)
      exact hFactor.trans (hTerm.trans hSub)
    have hScale : frameEnergy F v = eucSqNorm v * frameEnergy F u := by
      have hvEq : v = eucNorm v • u := by
        unfold u
        ext k
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp [hNe]
      conv_lhs => rw [hvEq]
      rw [frameEnergySmul, eucNormSq]
    rw [hScale]
    have hSqNonneg : 0 ≤ eucSqNorm v := eucSqNormNonneg v
    nlinarith

/-- **Reverse Bridge (Paley–Zygmund / Reverse Markov):**
any unit-bounded direction family with frame lower bound `γ` is quantitatively non-concentrated
near every hyperplane with explicit mass floor `(γ - η ^ 2) / (1 - η ^ 2)`. -/
theorem frameLowerBoundImpliesNonConcentrated {M d : ℕ} (F : WeightedDirFamily M d)
    {γ η : ℝ} (hη : 0 ≤ η) (hηLt : η ^ 2 < 1) (hFrame : FrameLowerBound F γ) :
    HyperplaneNonConcentrated F η ((γ - η ^ 2) / (1 - η ^ 2)) := by
  intro v hv
  let p : Fin M → Prop := fun i => η ≤ |eucDot (F.dir i) v|
  let S := Finset.univ.filter p
  let T := Finset.univ.filter (fun i => ¬ p i)
  have hSplitEnergy :
      frameEnergy F v =
        (∑ i ∈ S, F.weight i * (eucDot (F.dir i) v) ^ 2) +
        (∑ i ∈ T, F.weight i * (eucDot (F.dir i) v) ^ 2) := by
    unfold frameEnergy S T
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ p
      (fun i => F.weight i * (eucDot (F.dir i) v) ^ 2)).symm
  have hSplitWeight : (∑ i ∈ S, F.weight i) + (∑ i ∈ T, F.weight i) = 1 := by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ p F.weight
    rw [F.weightSum] at h
    exact h
  have hBoundS : ∑ i ∈ S, F.weight i * (eucDot (F.dir i) v) ^ 2 ≤ ∑ i ∈ S, F.weight i := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hcs := eucDotSqLeMulEucSqNorm (F.dir i) v
    have hLe1 : (eucDot (F.dir i) v) ^ 2 ≤ 1 := by
      rw [hv, mul_one] at hcs
      exact hcs.trans (F.dirNormLe i)
    nlinarith [F.weightNonneg i]
  have hBoundT :
      ∑ i ∈ T, F.weight i * (eucDot (F.dir i) v) ^ 2 ≤ (∑ i ∈ T, F.weight i) * η ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hLt : |eucDot (F.dir i) v| < η := not_le.mp (Finset.mem_filter.mp hi).2
    have hSq : (eucDot (F.dir i) v) ^ 2 ≤ η ^ 2 := by
      have h1 : |eucDot (F.dir i) v| ^ 2 ≤ η ^ 2 := by
        nlinarith [abs_nonneg (eucDot (F.dir i) v)]
      simpa [sq_abs] using h1
    exact mul_le_mul_of_nonneg_left hSq (F.weightNonneg i)
  have hGamma : γ ≤ frameEnergy F v := by
    have h := hFrame v
    rwa [hv, mul_one] at h
  have hDenPos : 0 < 1 - η ^ 2 := sub_pos.mpr hηLt
  rw [div_le_iff₀ hDenPos]
  nlinarith

/-- **Best-Observer Coverage from Frame Lower Bound (`∃ i`):**
under `FrameLowerBound F γ`, for EVERY unknown vector `v : Fin d → ℝ` there exists a positively
weighted direction `i` achieving `(eucDot (F.dir i) v) ^ 2 ≥ γ * eucSqNorm v`. -/
theorem existsDirAchievingFrameFloor {M d : ℕ} (F : WeightedDirFamily M d) {γ : ℝ}
    (hFrame : FrameLowerBound F γ) (v : Fin d → ℝ) :
    ∃ i : Fin M, 0 < F.weight i ∧ γ * eucSqNorm v ≤ (eucDot (F.dir i) v) ^ 2 := by
  by_contra hAll
  push Not at hAll
  have hStrict : frameEnergy F v < γ * eucSqNorm v := by
    have hPosExists : ∃ i₀ : Fin M, 0 < F.weight i₀ := by
      by_contra hZero
      push Not at hZero
      have hSumZero : ∑ i : Fin M, F.weight i = 0 :=
        Finset.sum_eq_zero fun i _ => le_antisymm (hZero i) (F.weightNonneg i)
      linarith [F.weightSum]
    obtain ⟨i₀, hi₀⟩ := hPosExists
    have hLe : ∀ i ∈ Finset.univ,
        F.weight i * (eucDot (F.dir i) v) ^ 2 ≤ F.weight i * (γ * eucSqNorm v) := by
      intro i _
      rcases eq_or_lt_of_le (F.weightNonneg i) with hEq | hPos
      · simp [← hEq]
      · exact mul_le_mul_of_nonneg_left (le_of_lt (hAll i hPos)) (le_of_lt hPos)
    have hLt : F.weight i₀ * (eucDot (F.dir i₀) v) ^ 2 < F.weight i₀ * (γ * eucSqNorm v) :=
      mul_lt_mul_of_pos_left (hAll i₀ hi₀) hi₀
    have hSumLt := Finset.sum_lt_sum hLe ⟨i₀, Finset.mem_univ i₀, hLt⟩
    have hRhs : ∑ i : Fin M, F.weight i * (γ * eucSqNorm v) = γ * eucSqNorm v := by
      rw [← Finset.sum_mul, F.weightSum, one_mul]
    unfold frameEnergy
    linarith
  linarith [hFrame v]

/-- Unit-vector corollary: under `(η, α)`-hyperplane non-concentration, EVERY unknown unit vector
`v` is seen by some positively weighted direction `i` with `|⟨dir i, v⟩| ≥ √α * η`. -/
theorem existsDirAchievingNonConcAbs {M d : ℕ} (F : WeightedDirFamily M d)
    {η α : ℝ} (hη : 0 ≤ η) (hα : 0 ≤ α) (hNC : HyperplaneNonConcentrated F η α)
    {v : Fin d → ℝ} (hv : eucSqNorm v = 1) :
    ∃ i : Fin M, 0 < F.weight i ∧ Real.sqrt α * η ≤ |eucDot (F.dir i) v| := by
  obtain ⟨i, hwi, hSq⟩ := existsDirAchievingFrameFloor F
    (nonConcentratedImpliesFrameLowerBound F hη hNC) v
  rw [hv, mul_one] at hSq
  refine ⟨i, hwi, ?_⟩
  have hLhsNonneg : 0 ≤ Real.sqrt α * η := mul_nonneg (Real.sqrt_nonneg α) hη
  have hPow : (Real.sqrt α * η) ^ 2 ≤ |eucDot (F.dir i) v| ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hα, sq_abs]
    exact hSq
  nlinarith [abs_nonneg (eucDot (F.dir i) v)]

/-- **Converse — Subspace Shell Concentration Wall:**
if every direction in `F` lies within Euclidean distance `δ` of an orthogonal projection `P`,
then for EVERY vector `v ∈ ker P` (`P.proj v = 0`), every single direction obeys
`|⟨dir i, v⟩| ≤ δ ‖v‖₂`, total frame energy is at most `δ² ‖v‖₂²` (regardless of roster size `M`),
and at `δ = 0` every `v ∈ ker P` is 100% blind (`⟨dir i, v⟩ = 0` for all `i`). -/
theorem subspaceShellConcentrationWall {M d : ℕ} (F : WeightedDirFamily M d)
    (P : OrthogonalProjection d) {δ : ℝ} (hδ : 0 ≤ δ)
    (hShell : ∀ i : Fin M, eucNorm (F.dir i - P.proj (F.dir i)) ≤ δ)
    {v : Fin d → ℝ} (hvKer : P.proj v = 0) :
    (∀ i : Fin M, |eucDot (F.dir i) v| ≤ δ * eucNorm v) ∧
    frameEnergy F v ≤ δ ^ 2 * eucSqNorm v ∧
    (δ = 0 → (∀ i : Fin M, eucDot (F.dir i) v = 0) ∧ frameEnergy F v = 0) := by
  have hEach : ∀ i : Fin M, |eucDot (F.dir i) v| ≤ δ * eucNorm v := by
    intro i
    have hDecomp := orthProjDotDecomp P (F.dir i) v
    rw [hvKer, eucDotZeroRight, zero_add, sub_zero] at hDecomp
    rw [hDecomp]
    calc
      |eucDot (F.dir i - P.proj (F.dir i)) v|
          ≤ eucNorm (F.dir i - P.proj (F.dir i)) * eucNorm v := absEucDotLeMulEucNorm _ _
      _ ≤ δ * eucNorm v := mul_le_mul_of_nonneg_right (hShell i) (eucNormNonneg v)
  have hEnergy : frameEnergy F v ≤ δ ^ 2 * eucSqNorm v := by
    unfold frameEnergy
    calc
      ∑ i : Fin M, F.weight i * (eucDot (F.dir i) v) ^ 2
          ≤ ∑ i : Fin M, F.weight i * (δ ^ 2 * eucSqNorm v) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hSq : (eucDot (F.dir i) v) ^ 2 ≤ δ ^ 2 * eucSqNorm v := by
              have h1 := hEach i
              have h2 : |eucDot (F.dir i) v| ^ 2 ≤ (δ * eucNorm v) ^ 2 := by
                nlinarith [abs_nonneg (eucDot (F.dir i) v), mul_nonneg hδ (eucNormNonneg v)]
              rw [sq_abs, mul_pow, eucNormSq] at h2
              exact h2
            exact mul_le_mul_of_nonneg_left hSq (F.weightNonneg i)
      _ = (∑ i : Fin M, F.weight i) * (δ ^ 2 * eucSqNorm v) := (Finset.sum_mul _ _ _).symm
      _ = δ ^ 2 * eucSqNorm v := by rw [F.weightSum, one_mul]
  refine ⟨hEach, hEnergy, fun hδ0 => ?_⟩
  subst hδ0
  have hZeroEach : ∀ i : Fin M, eucDot (F.dir i) v = 0 := by
    intro i
    have h := hEach i
    simp only [zero_mul] at h
    exact abs_nonpos_iff.mp h
  refine ⟨hZeroEach, ?_⟩
  unfold frameEnergy
  exact Finset.sum_eq_zero fun i _ => by simp [hZeroEach i]

/-! ## 2. Anti-`k`-Deletion / Capture Resilience & Three-Way Dumb-Baseline Separation -/

/-- Residual frame energy remaining after deleting / capturing a subset `S ⊆ Fin M`. -/
def residualFrameEnergy {M d : ℕ} (F : WeightedDirFamily M d) (S : Finset (Fin M))
    (v : Fin d → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ \ S, F.weight i * (eucDot (F.dir i) v) ^ 2

/-- **Anti-`k`-Deletion Frame Lower Bound:**
if `F` obeys `FrameLowerBound F γ` and every single direction carries weight at most `wMax`,
then deleting ANY subset `S` of at most `k` directions leaves residual frame energy at least
`(γ - k * wMax) * ‖v‖₂²` for EVERY unknown direction `v`. -/
theorem deletionResilientFrameBound {M d : ℕ} (F : WeightedDirFamily M d)
    {γ wMax : ℝ} (hFrame : FrameLowerBound F γ)
    (hCap : ∀ i : Fin M, F.weight i ≤ wMax)
    {k : ℕ} {S : Finset (Fin M)} (hCard : S.card ≤ k) (v : Fin d → ℝ) :
    (γ - (k : ℝ) * wMax) * eucSqNorm v ≤ residualFrameEnergy F S v := by
  have hSplit :
      residualFrameEnergy F S v +
        ∑ i ∈ S, F.weight i * (eucDot (F.dir i) v) ^ 2 = frameEnergy F v := by
    unfold residualFrameEnergy frameEnergy
    have hSub : S ⊆ Finset.univ := Finset.subset_univ S
    exact Finset.sum_sdiff hSub
  have hLost : ∑ i ∈ S, F.weight i * (eucDot (F.dir i) v) ^ 2 ≤
      (k : ℝ) * wMax * eucSqNorm v := by
    have hEach : ∑ i ∈ S, F.weight i * (eucDot (F.dir i) v) ^ 2 ≤
        ∑ _i ∈ S, wMax * eucSqNorm v := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hcs := eucDotSqLeMulEucSqNorm (F.dir i) v
      have hDotLe : (eucDot (F.dir i) v) ^ 2 ≤ eucSqNorm v := by
        nlinarith [F.dirNormLe i, eucSqNormNonneg v]
      have h1 : F.weight i * (eucDot (F.dir i) v) ^ 2 ≤ F.weight i * eucSqNorm v :=
        mul_le_mul_of_nonneg_left hDotLe (F.weightNonneg i)
      have h2 : F.weight i * eucSqNorm v ≤ wMax * eucSqNorm v :=
        mul_le_mul_of_nonneg_right (hCap i) (eucSqNormNonneg v)
      exact h1.trans h2
    have hConst : ∑ _i ∈ S, wMax * eucSqNorm v = (S.card : ℝ) * (wMax * eucSqNorm v) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hCardR : (S.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hCard
    have hwMaxNonneg : 0 ≤ wMax := by
      by_cases hM : Nonempty (Fin M)
      · obtain ⟨i₀⟩ := hM
        exact (F.weightNonneg i₀).trans (hCap i₀)
      · have hEmpty : S = ∅ := by
          ext i
          exact absurd ⟨i⟩ hM
        subst hEmpty
        simp only [Finset.card_empty, Nat.cast_zero, zero_mul] at hConst
        -- If `Fin M` is empty, `∑ i, weight i = 0 ≠ 1`, contradiction.
        have hZero : ∑ i : Fin M, F.weight i = 0 :=
          Finset.sum_eq_zero fun i _ => absurd ⟨i⟩ hM
        linarith [F.weightSum]
    have hProdNonneg : 0 ≤ wMax * eucSqNorm v := mul_nonneg hwMaxNonneg (eucSqNormNonneg v)
    calc
      ∑ i ∈ S, F.weight i * (eucDot (F.dir i) v) ^ 2
          ≤ (S.card : ℝ) * (wMax * eucSqNorm v) := by linarith
      _ ≤ (k : ℝ) * (wMax * eucSqNorm v) := mul_le_mul_of_nonneg_right hCardR hProdNonneg
      _ = (k : ℝ) * wMax * eucSqNorm v := by ring
  linarith [hFrame v]

/-- **Surviving Observer Under Arbitrary `k`-Deletion:**
whenever `k * wMax < γ`, deleting ANY `S` with `S.card ≤ k` still leaves an uncaptured
direction `i ∉ S` achieving `(eucDot (F.dir i) v) ^ 2 ≥ (γ - k * wMax) * eucSqNorm v`
for EVERY nonzero unknown risk `v`. -/
theorem existsSurvivingDirAfterDeletions {M d : ℕ} (F : WeightedDirFamily M d)
    {γ wMax : ℝ} (hFrame : FrameLowerBound F γ)
    (hCap : ∀ i : Fin M, F.weight i ≤ wMax)
    {k : ℕ} {S : Finset (Fin M)} (hCard : S.card ≤ k)
    (hMargin : (k : ℝ) * wMax < γ) {v : Fin d → ℝ} (hv : v ≠ 0) :
    ∃ i : Fin M, i ∉ S ∧ 0 < F.weight i ∧
      (γ - (k : ℝ) * wMax) * eucSqNorm v ≤ (eucDot (F.dir i) v) ^ 2 := by
  have hRes := deletionResilientFrameBound F hFrame hCap hCard v
  have hvPos : 0 < eucSqNorm v := by
    have hNe : eucSqNorm v ≠ 0 := fun h => hv ((eucSqNormEqZeroIff v).mp h)
    exact lt_of_le_of_ne (eucSqNormNonneg v) hNe.symm
  have hResPos : 0 < residualFrameEnergy F S v := by
    have hPos : 0 < (γ - (k : ℝ) * wMax) * eucSqNorm v :=
      mul_pos (sub_pos.mpr hMargin) hvPos
    linarith
  have hSumWeightLe : ∑ i ∈ Finset.univ \ S, F.weight i ≤ 1 := by
    calc
      ∑ i ∈ Finset.univ \ S, F.weight i ≤ ∑ i : Fin M, F.weight i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset)
          fun i _ _ => F.weightNonneg i
      _ = 1 := F.weightSum
  by_contra hNone
  push Not at hNone
  have hBound : residualFrameEnergy F S v < (γ - (k : ℝ) * wMax) * eucSqNorm v := by
    have hExistPos : ∃ i₀ ∈ Finset.univ \ S, 0 < F.weight i₀ := by
      by_contra hAllZ
      push Not at hAllZ
      have hResZ : residualFrameEnergy F S v = 0 := by
        unfold residualFrameEnergy
        refine Finset.sum_eq_zero fun i hi => ?_
        have hwi : F.weight i = 0 := le_antisymm (hAllZ i hi) (F.weightNonneg i)
        simp [hwi]
      linarith
    obtain ⟨i₀, hi₀Mem, hi₀Pos⟩ := hExistPos
    have hLe : ∀ i ∈ Finset.univ \ S,
        F.weight i * (eucDot (F.dir i) v) ^ 2 ≤
          F.weight i * ((γ - (k : ℝ) * wMax) * eucSqNorm v) := by
      intro i hi
      have hNotS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      rcases eq_or_lt_of_le (F.weightNonneg i) with hEq | hPos
      · simp [← hEq]
      · exact mul_le_mul_of_nonneg_left (le_of_lt (hNone i hNotS hPos)) (le_of_lt hPos)
    have hLt : F.weight i₀ * (eucDot (F.dir i₀) v) ^ 2 <
        F.weight i₀ * ((γ - (k : ℝ) * wMax) * eucSqNorm v) :=
      mul_lt_mul_of_pos_left (hNone i₀ (Finset.mem_sdiff.mp hi₀Mem).2 hi₀Pos) hi₀Pos
    have hSumLt := Finset.sum_lt_sum hLe ⟨i₀, hi₀Mem, hLt⟩
    have hRhs :
        ∑ i ∈ Finset.univ \ S, F.weight i * ((γ - (k : ℝ) * wMax) * eucSqNorm v) ≤
          (γ - (k : ℝ) * wMax) * eucSqNorm v := by
      rw [← Finset.sum_mul]
      have hPos : 0 < (γ - (k : ℝ) * wMax) * eucSqNorm v :=
        mul_pos (sub_pos.mpr hMargin) hvPos
      nlinarith
    unfold residualFrameEnergy
    linarith
  linarith

/-- Homogeneous 4-copy concentrated family in `ℝ²`: all 4 observers look along `e₀ = ![1, 0]`. -/
noncomputable def homogeneous4Family : WeightedDirFamily 4 2 where
  dir := fun _ => ![1, 0]
  weight := fun _ => (1 : ℝ) / 4
  weightNonneg := fun _ => by norm_num
  weightSum := by norm_num [Fin.sum_univ_four]
  dirNormLe := fun _ => by norm_num [eucSqNorm, eucDot, Fin.sum_univ_two]

/-- Minimal 2-direction orthogonal basis in `ℝ²`: `[e₀, e₁]`. Covers all `v`, zero deletion slack. -/
noncomputable def minimalOrtho2Family : WeightedDirFamily 2 2 where
  dir := fun i => match i.1 with | 0 => ![1, 0] | _ => ![0, 1]
  weight := fun _ => (1 : ℝ) / 2
  weightNonneg := fun _ => by norm_num
  weightSum := by norm_num [Fin.sum_univ_two]
  dirNormLe := fun i => by
    fin_cases i <;> norm_num [eucSqNorm, eucDot, Fin.sum_univ_two]

/-- Redundant 4-direction tight frame in `ℝ²`: `e₀, e₁, (e₀+e₁)/√2, (e₀-e₁)/√2`. -/
noncomputable def redundantTight4Family : WeightedDirFamily 4 2 where
  dir := fun i =>
    match i.1 with
    | 0 => ![1, 0]
    | 1 => ![0, 1]
    | 2 => ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
    | _ => ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)]
  weight := fun _ => (1 : ℝ) / 4
  weightNonneg := fun _ => by norm_num
  weightSum := by norm_num [Fin.sum_univ_four]
  dirNormLe := fun i => by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    fin_cases i
    · norm_num [eucSqNorm, eucDot, Fin.sum_univ_two]
    · norm_num [eucSqNorm, eucDot, Fin.sum_univ_two]
    · simp only [eucSqNorm, eucDot, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have : 1 / Real.sqrt 2 * (1 / Real.sqrt 2) + 1 / Real.sqrt 2 * (1 / Real.sqrt 2) = 1 := by
        field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
        linarith
      linarith
    · simp only [eucSqNorm, eucDot, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have : 1 / Real.sqrt 2 * (1 / Real.sqrt 2) +
          -(1 / Real.sqrt 2) * -(1 / Real.sqrt 2) = 1 := by
        field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
        linarith
      linarith

theorem minimalOrtho2FrameLowerBound : FrameLowerBound minimalOrtho2Family (1 / 2) := by
  intro v
  simp only [frameEnergy, minimalOrtho2Family, eucSqNorm, eucDot, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf
  linarith

theorem redundantTight4FrameLowerBound : FrameLowerBound redundantTight4Family (1 / 2) := by
  intro v
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hNe : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  simp only [frameEnergy, redundantTight4Family, eucSqNorm, eucDot, Fin.sum_univ_four,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hEq :
      (1 : ℝ) / 4 * (1 * v 0 + 0 * v 1) ^ 2 +
      1 / 4 * (0 * v 0 + 1 * v 1) ^ 2 +
      1 / 4 * (1 / Real.sqrt 2 * v 0 + 1 / Real.sqrt 2 * v 1) ^ 2 +
      1 / 4 * (1 / Real.sqrt 2 * v 0 + -(1 / Real.sqrt 2) * v 1) ^ 2 =
      1 / 2 * (v 0 * v 0 + v 1 * v 1) := by
    field_simp [hNe]
    nlinarith [h2]
  linarith

/-- **Three-Way Dumb-Baseline Separation Witness (`deletionResilienceThreeWayWitness`):**
1. **Homogeneous 4-copy echo chamber:** zero frame energy on `e₁ = ![0, 1]` despite `M = 4`.
2. **Minimal orthogonal 2-basis:** full coverage `γ = 1/2` when intact, yet deleting `1` observer
   (`{1}`) collapses residual energy on `e₁` to `0`.
3. **Redundant 4-direction tight frame:** full coverage `γ = 1/2` AND survives EVERY `1`-deletion
   (`S.card ≤ 1`) with uniform residual energy `≥ (1/4) ‖v‖₂²` and a surviving observer seeing
   `≥ (1/2) ‖v‖₂` for EVERY nonzero unknown risk `v`. -/
theorem deletionResilienceThreeWayWitness :
    frameEnergy homogeneous4Family ![0, 1] = 0 ∧
    (FrameLowerBound minimalOrtho2Family (1 / 2) ∧
      residualFrameEnergy minimalOrtho2Family ({(1 : Fin 2)} : Finset (Fin 2)) ![0, 1] = 0) ∧
    (FrameLowerBound redundantTight4Family (1 / 2) ∧
      ∀ (S : Finset (Fin 4)), S.card ≤ 1 → ∀ v : Fin 2 → ℝ, v ≠ 0 →
        (1 / 4 : ℝ) * eucSqNorm v ≤ residualFrameEnergy redundantTight4Family S v ∧
        ∃ i : Fin 4, i ∉ S ∧ (1 / 4 : ℝ) * eucSqNorm v ≤ (eucDot (redundantTight4Family.dir i) v) ^ 2) := by
  refine ⟨?_, ⟨minimalOrtho2FrameLowerBound, ?_⟩, ⟨redundantTight4FrameLowerBound, ?_⟩⟩
  · norm_num [frameEnergy, homogeneous4Family, eucDot, Fin.sum_univ_four, Fin.sum_univ_two]
  · have hSdiff : (Finset.univ \ ({(1 : Fin 2)} : Finset (Fin 2))) = {(0 : Fin 2)} := by decide
    rw [residualFrameEnergy, hSdiff]
    norm_num [minimalOrtho2Family, eucDot, Fin.sum_univ_two]
  · intro S hCard v hv
    have hRes := deletionResilientFrameBound redundantTight4Family redundantTight4FrameLowerBound
      (wMax := 1 / 4) (fun _ => le_rfl) hCard v
    have hSurv := existsSurvivingDirAfterDeletions redundantTight4Family
      redundantTight4FrameLowerBound (wMax := 1 / 4) (fun _ => le_rfl) hCard
      (by norm_num) hv
    obtain ⟨i, hiNotS, _, hiBound⟩ := hSurv
    norm_num at hRes hiBound
    exact ⟨hRes, i, hiNotS, hiBound⟩

/-! ## 3. Two-Stage & Iterated `r`-Stage Residual (Spherical Radial) Non-Concentration -/

/-- Orthogonal residual of direction `u` onto `ker P` (the finite-dimensional counterpart of
projecting remaining directions orthogonally to the first stage). -/
def residualDir {d : ℕ} (P : OrthogonalProjection d) (u : Fin d → ℝ) : Fin d → ℝ :=
  u - P.proj u

/-- Residual frame energy of Stage-2 family `F` projected onto `ker P`. -/
def residualFrameEnergyOnKernel {M d : ℕ} (P : OrthogonalProjection d)
    (F : WeightedDirFamily M d) (v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin M, F.weight i * (eucDot (residualDir P (F.dir i)) v) ^ 2

theorem residualDotEqOnKernel {d : ℕ} (P : OrthogonalProjection d) (u v : Fin d → ℝ) :
    eucDot (residualDir P u) v = eucDot (residualDir P u) (v - P.proj v) := by
  unfold residualDir
  have hZero : eucDot (u - P.proj u) (P.proj v) = 0 := by
    rw [eucDotSubLeft, P.symmetric u (P.proj v), P.idempotent v, sub_self]
  rw [eucDotSubRight, hZero, sub_zero]

theorem residualFrameEnergyDependsOnlyOnKernel {M d : ℕ} (P : OrthogonalProjection d)
    (F : WeightedDirFamily M d) (v : Fin d → ℝ) :
    residualFrameEnergyOnKernel P F v = residualFrameEnergyOnKernel P F (v - P.proj v) := by
  unfold residualFrameEnergyOnKernel
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [residualDotEqOnKernel P (F.dir i) v]

/-- Stage-2 family `F` is `γ`-nonconcentrated on the Stage-1 blind kernel `ker P`. -/
def KernelResidualNonConcentrated {M d : ℕ} (P : OrthogonalProjection d)
    (F : WeightedDirFamily M d) (γ : ℝ) : Prop :=
  ∀ v : Fin d → ℝ, P.proj v = 0 → γ * eucSqNorm v ≤ residualFrameEnergyOnKernel P F v

/-- **Two-Stage Residual Non-Concentration Guarantee (`twoStageResidualNonConcCoversAll`):**
when Stage-1 orthogonal projection `P₁` is paired with Stage-2 observers `F₂` whose residuals onto
`ker P₁` satisfy `KernelResidualNonConcentrated P₁ F₂ γ₂`, EVERY unknown ambient direction `v`
is covered with combined energy `≥ min 1 γ₂ * ‖v‖₂²`, and for any split `t ∈ [0, 1]`, either
Stage-1 sees `‖P₁ v‖₂² ≥ (1 - t) ‖v‖₂²` or some Stage-2 observer sees residual energy
`≥ t * γ₂ * ‖v‖₂²`. -/
theorem twoStageResidualNonConcCoversAll {M d : ℕ}
    (P₁ : OrthogonalProjection d) (F₂ : WeightedDirFamily M d) {γ₂ : ℝ}
    (hResNC : KernelResidualNonConcentrated P₁ F₂ γ₂) (v : Fin d → ℝ) :
    min 1 γ₂ * eucSqNorm v ≤
      eucSqNorm (P₁.proj v) + residualFrameEnergyOnKernel P₁ F₂ v ∧
    (∀ t : ℝ, 0 ≤ t →
      (1 - t) * eucSqNorm v ≤ eucSqNorm (P₁.proj v) ∨
      ∃ i : Fin M, 0 < F₂.weight i ∧
        t * γ₂ * eucSqNorm v ≤ (eucDot (residualDir P₁ (F₂.dir i)) v) ^ 2) := by
  have hKer : P₁.proj (v - P₁.proj v) = 0 := by
    rw [map_sub, P₁.idempotent, sub_self]
  have hResBound : γ₂ * eucSqNorm (v - P₁.proj v) ≤ residualFrameEnergyOnKernel P₁ F₂ v := by
    rw [residualFrameEnergyDependsOnlyOnKernel P₁ F₂ v]
    exact hResNC (v - P₁.proj v) hKer
  have hPyth := orthProjPythagoras P₁ v
  have hMinBound :
      min 1 γ₂ * eucSqNorm v ≤ eucSqNorm (P₁.proj v) + residualFrameEnergyOnKernel P₁ F₂ v := by
    have h1 : min 1 γ₂ * eucSqNorm (P₁.proj v) ≤ 1 * eucSqNorm (P₁.proj v) :=
      mul_le_mul_of_nonneg_right (min_le_left 1 γ₂) (eucSqNormNonneg _)
    have h2 : min 1 γ₂ * eucSqNorm (v - P₁.proj v) ≤ γ₂ * eucSqNorm (v - P₁.proj v) :=
      mul_le_mul_of_nonneg_right (min_le_right 1 γ₂) (eucSqNormNonneg _)
    calc
      min 1 γ₂ * eucSqNorm v
          = min 1 γ₂ * eucSqNorm (P₁.proj v) + min 1 γ₂ * eucSqNorm (v - P₁.proj v) := by
            rw [← hPyth, mul_add]
      _ ≤ eucSqNorm (P₁.proj v) + residualFrameEnergyOnKernel P₁ F₂ v := by linarith
  refine ⟨hMinBound, fun t ht => ?_⟩
  by_cases hStage1 : (1 - t) * eucSqNorm v ≤ eucSqNorm (P₁.proj v)
  · exact Or.inl hStage1
  · right
    have hKerLarge : t * eucSqNorm v ≤ eucSqNorm (v - P₁.proj v) := by linarith
    -- Pick a positively weighted Stage-2 observer achieving at least the average residual energy.
    by_contra hNone
    push Not at hNone
    have hPosExists : ∃ i₀ : Fin M, 0 < F₂.weight i₀ := by
      by_contra hZero
      push Not at hZero
      have hSumZero : ∑ i : Fin M, F₂.weight i = 0 :=
        Finset.sum_eq_zero fun i _ => le_antisymm (hZero i) (F₂.weightNonneg i)
      linarith [F₂.weightSum]
    obtain ⟨i₀, hi₀⟩ := hPosExists
    have hLe : ∀ i ∈ Finset.univ,
        F₂.weight i * (eucDot (residualDir P₁ (F₂.dir i)) v) ^ 2 ≤
          F₂.weight i * (t * γ₂ * eucSqNorm v) := by
      intro i _
      rcases eq_or_lt_of_le (F₂.weightNonneg i) with hEq | hPos
      · simp [← hEq]
      · exact mul_le_mul_of_nonneg_left (le_of_lt (hNone i hPos)) (le_of_lt hPos)
    have hLt :
        F₂.weight i₀ * (eucDot (residualDir P₁ (F₂.dir i₀)) v) ^ 2 <
          F₂.weight i₀ * (t * γ₂ * eucSqNorm v) :=
      mul_lt_mul_of_pos_left (hNone i₀ hi₀) hi₀
    have hSumLt := Finset.sum_lt_sum hLe ⟨i₀, Finset.mem_univ i₀, hLt⟩
    have hRhs : ∑ i : Fin M, F₂.weight i * (t * γ₂ * eucSqNorm v) = t * γ₂ * eucSqNorm v := by
      rw [← Finset.sum_mul, F₂.weightSum, one_mul]
    have hResGe : t * γ₂ * eucSqNorm v ≤ residualFrameEnergyOnKernel P₁ F₂ v := by
      by_cases hγ : 0 ≤ γ₂
      · have hMul : γ₂ * (t * eucSqNorm v) ≤ γ₂ * eucSqNorm (v - P₁.proj v) :=
          mul_le_mul_of_nonneg_left hKerLarge hγ
        linarith
      · have hNeg : t * γ₂ * eucSqNorm v ≤ 0 := by
          have h1 : t * γ₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_ge hγ)
          exact mul_nonpos_of_nonpos_of_nonneg h1 (eucSqNormNonneg v)
        have hNonneg : 0 ≤ residualFrameEnergyOnKernel P₁ F₂ v :=
          Finset.sum_nonneg fun i _ => mul_nonneg (F₂.weightNonneg i) (sq_nonneg _)
        linarith
    unfold residualFrameEnergyOnKernel at hResGe
    linarith

/-- Orthogonal projection onto coordinate `0` in `ℝ³`: `![x 0, 0, 0]`. -/
def projCoord0In3D : OrthogonalProjection 3 where
  proj :=
    { toFun := fun x => ![x 0, 0, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun r x => by ext i; fin_cases i <;> simp }
  idempotent := fun x => by ext i; fin_cases i <;> simp
  symmetric := fun x y => by
    simp [eucDot, Fin.sum_univ_three]

/-- Stage-2 family in `ℝ³` spanning the 2D plane `span{e₀, e₁}`:
`e₀`, `(e₀ + e₁)/√2`, `(e₀ - e₁)/√2`. Positive ambient energy on both `e₀` and `e₁`, yet residuals
onto `ker(projCoord0In3D)` collapse onto the 1D line `span{e₁}`. -/
noncomputable def stage2AmbientSpreadKernelCollapsed3D : WeightedDirFamily 3 3 where
  dir := fun i =>
    match i.1 with
    | 0 => ![1, 0, 0]
    | 1 => ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0]
    | _ => ![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0]
  weight := fun _ => (1 : ℝ) / 3
  weightNonneg := fun _ => by norm_num
  weightSum := by norm_num [Fin.sum_univ_three]
  dirNormLe := fun i => by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hNe : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    fin_cases i
    · simp [eucSqNorm, eucDot, Fin.sum_univ_three]
    · simp only [eucSqNorm, eucDot, Fin.sum_univ_three]
      change 1 / Real.sqrt 2 * (1 / Real.sqrt 2) + 1 / Real.sqrt 2 * (1 / Real.sqrt 2) + 0 * 0 ≤ 1
      have : 1 / Real.sqrt 2 * (1 / Real.sqrt 2) + 1 / Real.sqrt 2 * (1 / Real.sqrt 2) + 0 * 0 = 1 := by
        field_simp [hNe]
        linarith
      linarith
    · simp only [eucSqNorm, eucDot, Fin.sum_univ_three]
      change 1 / Real.sqrt 2 * (1 / Real.sqrt 2) + -(1 / Real.sqrt 2) * -(1 / Real.sqrt 2) + 0 * 0 ≤ 1
      have : 1 / Real.sqrt 2 * (1 / Real.sqrt 2) + -(1 / Real.sqrt 2) * -(1 / Real.sqrt 2) + 0 * 0 = 1 := by
        field_simp [hNe]
        linarith
      linarith

/-- **3D Counterexample — Ambiently 2D-Spanning Stage-2 Still Blinds `ker P₁`:**
in `ℝ³`, `stage2AmbientSpreadKernelCollapsed3D` has strictly positive ambient energy on both `e₀`
and `e₁`, yet all residuals onto `ker(projCoord0In3D)` collapse onto `span{e₁}`, leaving
`e₂ = ![0, 0, 1]` 100% blind to both Stage-1 `P₁` and every Stage-2 observer. -/
theorem twoStageAmbientNonCollinearYetKernelBlindWitness :
    0 < frameEnergy stage2AmbientSpreadKernelCollapsed3D ![1, 0, 0] ∧
    0 < frameEnergy stage2AmbientSpreadKernelCollapsed3D ![0, 1, 0] ∧
    projCoord0In3D.proj ![0, 0, 1] = 0 ∧
    (∀ i : Fin 3, eucDot (stage2AmbientSpreadKernelCollapsed3D.dir i) ![0, 0, 1] = 0) ∧
    residualFrameEnergyOnKernel projCoord0In3D stage2AmbientSpreadKernelCollapsed3D ![0, 0, 1] = 0 := by
  have h2Pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2Sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hInvPos : (0 : ℝ) < 1 / Real.sqrt 2 := div_pos one_pos h2Pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [frameEnergy, stage2AmbientSpreadKernelCollapsed3D, eucDot, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    positivity
  · simp only [frameEnergy, stage2AmbientSpreadKernelCollapsed3D, eucDot, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have hTermPos : 0 < (1 : ℝ) / 3 * (1 / Real.sqrt 2 * 1) ^ 2 := by positivity
    nlinarith [sq_nonneg (-(1 / Real.sqrt 2) * (1 : ℝ))]
  · ext i; fin_cases i <;> simp [projCoord0In3D]
  · intro i
    fin_cases i <;> simp [stage2AmbientSpreadKernelCollapsed3D, eucDot, Fin.sum_univ_three]
  · simp [residualFrameEnergyOnKernel, residualDir, projCoord0In3D,
      stage2AmbientSpreadKernelCollapsed3D, eucDot, Fin.sum_univ_three]

/-- Pairwise orthogonality of a list of orthogonal projections (modeling `r` orthogonal compression
stages `P₁, ..., P_r`). -/
def PairwiseOrthProj {d : ℕ} : List (OrthogonalProjection d) → Prop
  | [] => True
  | P :: Ps => (∀ Q ∈ Ps, ∀ x, P.proj (Q.proj x) = 0) ∧ PairwiseOrthProj Ps

/-- Sum of linear maps of a list of orthogonal projections. -/
def sumProjMap {d : ℕ} : List (OrthogonalProjection d) → (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)
  | [] => 0
  | P :: Ps => P.proj + sumProjMap Ps

theorem sumProjMap_apply {d : ℕ} (Ps : List (OrthogonalProjection d)) (x : Fin d → ℝ) :
    sumProjMap Ps x = (Ps.map (fun P => P.proj x)).sum := by
  induction Ps with
  | nil => rfl
  | cons P Ps ih =>
    simp [sumProjMap, ih]

private theorem orthPairSymm {d : ℕ} {P Q : OrthogonalProjection d}
    (hPQ : ∀ x, P.proj (Q.proj x) = 0) (x : Fin d → ℝ) :
    Q.proj (P.proj x) = 0 := by
  apply (eucSqNormEqZeroIff _).mp
  unfold eucSqNorm
  have h1 : eucDot (Q.proj (P.proj x)) (Q.proj (P.proj x)) =
      eucDot (P.proj x) (Q.proj (Q.proj (P.proj x))) := Q.symmetric _ _
  rw [h1, Q.idempotent, P.symmetric, hPQ, eucDotZeroRight]

private theorem sumProj_symmetric {d : ℕ} (Ps : List (OrthogonalProjection d)) (x y : Fin d → ℝ) :
    eucDot (sumProjMap Ps x) y = eucDot x (sumProjMap Ps y) := by
  induction Ps with
  | nil => simp [sumProjMap, eucDotZeroLeft, eucDotZeroRight]
  | cons P Ps ih =>
    simp only [sumProjMap, LinearMap.add_apply, eucDotAddLeft, eucDotAddRight]
    rw [P.symmetric, ih]

private theorem sumProj_idempotent {d : ℕ} {Ps : List (OrthogonalProjection d)}
    (hOrth : PairwiseOrthProj Ps) (x : Fin d → ℝ) :
    sumProjMap Ps (sumProjMap Ps x) = sumProjMap Ps x := by
  induction Ps with
  | nil => simp [sumProjMap]
  | cons P Ps ih =>
    rcases hOrth with ⟨hCross, hRest⟩
    have hP_sum : ∀ y, P.proj (sumProjMap Ps y) = 0 := by
      intro y
      clear ih
      induction Ps with
      | nil => simp [sumProjMap]
      | cons Q Qs ihQ =>
        simp only [sumProjMap, LinearMap.add_apply, map_add]
        rw [hCross Q (List.mem_cons_self ..) y, zero_add]
        exact ihQ (fun R hR => hCross R (List.mem_cons_of_mem Q hR)) hRest.2
    have hSum_P : ∀ y, sumProjMap Ps (P.proj y) = 0 := by
      intro y
      clear ih hP_sum
      induction Ps with
      | nil => simp [sumProjMap]
      | cons Q Qs ihQ =>
        simp only [sumProjMap, LinearMap.add_apply]
        rw [orthPairSymm (hCross Q (List.mem_cons_self ..)) y, zero_add]
        exact ihQ (fun R hR => hCross R (List.mem_cons_of_mem Q hR)) hRest.2
    simp only [sumProjMap, LinearMap.add_apply, map_add]
    rw [P.idempotent, hP_sum x, hSum_P x, ih hRest, add_zero, zero_add]

/-- Aggregate orthogonal projection of a pairwise-orthogonal `r`-stage chain `Ps`. -/
def chainProj {d : ℕ} (Ps : List (OrthogonalProjection d))
    (hOrth : PairwiseOrthProj Ps) : OrthogonalProjection d where
  proj := sumProjMap Ps
  idempotent := sumProj_idempotent hOrth
  symmetric := sumProj_symmetric Ps

theorem chainProjSqNormEqSum {d : ℕ} (Ps : List (OrthogonalProjection d))
    (hOrth : PairwiseOrthProj Ps) (v : Fin d → ℝ) :
    eucSqNorm ((chainProj Ps hOrth).proj v) = (Ps.map (fun P => eucSqNorm (P.proj v))).sum := by
  induction Ps with
  | nil => simp [chainProj, sumProjMap, eucSqNormZero]
  | cons P Ps ih =>
    rcases hOrth with ⟨hCross, hRest⟩
    have hDotZero : eucDot (P.proj v) (sumProjMap Ps v) = 0 := by
      rw [P.symmetric]
      have hP_sum : P.proj (sumProjMap Ps v) = 0 := by
        clear ih
        induction Ps with
        | nil => simp [sumProjMap]
        | cons Q Qs ihQ =>
          simp only [sumProjMap, LinearMap.add_apply, map_add]
          rw [hCross Q (List.mem_cons_self ..) v, zero_add]
          exact ihQ (fun R hR => hCross R (List.mem_cons_of_mem Q hR)) hRest.2
      rw [hP_sum, eucDotZeroRight]
    change eucSqNorm (P.proj v + sumProjMap Ps v) =
      eucSqNorm (P.proj v) + (Ps.map (fun Q => eucSqNorm (Q.proj v))).sum
    rw [eucSqNormAdd, hDotZero, mul_zero, add_zero]
    congr 1
    exact ih hRest

/-- **Iterated `r`-Stage Residual Non-Concentration Guarantee (`iteratedResidualChainCoversAll`):**
for ANY finite chain of pairwise-orthogonal compression stages `Ps = [P₁, ..., P_r]` followed by
a final residual observer family `F_rem` that stays `γ`-nonconcentrated on the remaining blind
kernel `ker(chainProj Ps)`, EVERY unknown ambient vector `v` satisfies
`min 1 γ * ‖v‖₂² ≤ ∑_{s=1}^r ‖P_s v‖₂² + residualFrameEnergyOnKernel (chainProj Ps) F_rem v`. -/
theorem iteratedResidualChainCoversAll {M d : ℕ}
    (Ps : List (OrthogonalProjection d)) (hOrth : PairwiseOrthProj Ps)
    (F_rem : WeightedDirFamily M d) {γ : ℝ}
    (hRemNC : KernelResidualNonConcentrated (chainProj Ps hOrth) F_rem γ)
    (v : Fin d → ℝ) :
    min 1 γ * eucSqNorm v ≤
      (Ps.map (fun P => eucSqNorm (P.proj v))).sum +
        residualFrameEnergyOnKernel (chainProj Ps hOrth) F_rem v := by
  have hTwo := (twoStageResidualNonConcCoversAll (chainProj Ps hOrth) F_rem hRemNC v).1
  rwa [chainProjSqNormEqSum Ps hOrth v] at hTwo

/-! ## 4. Affine Vantage-Point Separation (Linear Counterpart of Radial Projection) -/

/-- Weighted centroid `x̄ = ∑ i, w_i x_i` of vantage points `x : Fin M → Fin d → ℝ`. -/
def vantageCentroid {M d : ℕ} (x : Fin M → Fin d → ℝ) (w : Fin M → ℝ) : Fin d → ℝ :=
  fun k => ∑ i : Fin M, w i * x i k

/-- **Radial / Vantage-Point Separation (`radialVantageSeparation`):**
if the centered vantage points `x i - x̄` form a `γ`-nonconcentrated `WeightedDirFamily` (`γ > 0`),
then for EVERY pair of distinct target states `y₁ ≠ y₂`, there exists a positively weighted
vantage point `i` separating the displacement `y₁ - y₂` with
`(⟨x i - x̄, y₁ - y₂⟩)² ≥ γ * ‖y₁ - y₂‖₂² > 0`. -/
theorem radialVantageSeparation {M d : ℕ}
    (x : Fin M → Fin d → ℝ) (F : WeightedDirFamily M d) {γ : ℝ}
    (hCentered : ∀ i, F.dir i = x i - vantageCentroid x F.weight)
    (hFrame : FrameLowerBound F γ) (hγ : 0 < γ)
    {y₁ y₂ : Fin d → ℝ} (hNe : y₁ ≠ y₂) :
    ∃ i : Fin M, 0 < F.weight i ∧
      γ * eucSqNorm (y₁ - y₂) ≤ (eucDot (x i - vantageCentroid x F.weight) (y₁ - y₂)) ^ 2 ∧
      eucDot (x i - vantageCentroid x F.weight) (y₁ - y₂) ≠ 0 := by
  obtain ⟨i, hwi, hSq⟩ := existsDirAchievingFrameFloor F hFrame (y₁ - y₂)
  rw [hCentered i] at hSq
  have hDiffNe : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hNe
  have hNormPos : 0 < eucSqNorm (y₁ - y₂) :=
    lt_of_le_of_ne (eucSqNormNonneg _) (fun h => hDiffNe ((eucSqNormEqZeroIff _).mp h.symm))
  have hDotNe : eucDot (x i - vantageCentroid x F.weight) (y₁ - y₂) ≠ 0 := by
    intro hZ
    rw [hZ, zero_pow (by norm_num)] at hSq
    nlinarith
  exact ⟨i, hwi, hSq, hDotNe⟩

/-- **Converse — Coplanar Vantage-Point Blind Displacement:**
if all vantage points `x i` lie in an affine subspace `x₀ + im P`, then EVERY target displacement
`y₁ - y₂ ∈ ker P` has identically zero inner product with every centered vantage vector `x i - x₀`
and yields identical squared distances `‖y₁ - x i‖₂² - ‖y₂ - x i‖₂² = ‖y₁ - x₀‖₂² - ‖y₂ - x₀‖₂²`
across ALL vantage points `i`. -/
theorem coplanarVantageBlindDisplacement {M d : ℕ}
    (P : OrthogonalProjection d) (x₀ : Fin d → ℝ) (x : Fin M → Fin d → ℝ)
    (hCoplanar : ∀ i : Fin M, P.proj (x i - x₀) = x i - x₀)
    {y₁ y₂ : Fin d → ℝ} (hDispKer : P.proj (y₁ - y₂) = 0) :
    (∀ i : Fin M, eucDot (x i - x₀) (y₁ - y₂) = 0) ∧
    (∀ i j : Fin M,
      eucSqNorm (y₁ - x i) - eucSqNorm (y₂ - x i) =
      eucSqNorm (y₁ - x j) - eucSqNorm (y₂ - x j)) := by
  have hZeroDot : ∀ i : Fin M, eucDot (x i - x₀) (y₁ - y₂) = 0 := by
    intro i
    rw [← hCoplanar i, P.symmetric, hDispKer, eucDotZeroRight]
  refine ⟨hZeroDot, fun i j => ?_⟩
  have hConst : ∀ k : Fin M,
      eucSqNorm (y₁ - x k) - eucSqNorm (y₂ - x k) =
      eucSqNorm (y₁ - x₀) - eucSqNorm (y₂ - x₀) := by
    intro k
    have h1 : y₁ - x k = (y₁ - x₀) - (x k - x₀) := by
      ext m; simp only [Pi.sub_apply]; ring
    have h2 : y₂ - x k = (y₂ - x₀) - (x k - x₀) := by
      ext m; simp only [Pi.sub_apply]; ring
    have hSq1 : eucSqNorm (y₁ - x k) =
        eucSqNorm (y₁ - x₀) - 2 * eucDot (y₁ - x₀) (x k - x₀) + eucSqNorm (x k - x₀) := by
      rw [h1]; exact eucSqNormSub (y₁ - x₀) (x k - x₀)
    have hSq2 : eucSqNorm (y₂ - x k) =
        eucSqNorm (y₂ - x₀) - 2 * eucDot (y₂ - x₀) (x k - x₀) + eucSqNorm (x k - x₀) := by
      rw [h2]; exact eucSqNormSub (y₂ - x₀) (x k - x₀)
    have hDotDiff : eucDot (y₁ - x₀) (x k - x₀) - eucDot (y₂ - x₀) (x k - x₀) = 0 := by
      rw [← eucDotSubLeft]
      have hSub : (y₁ - x₀) - (y₂ - x₀) = y₁ - y₂ := by
        ext m; simp only [Pi.sub_apply]; ring
      rw [hSub, eucDotComm, hZeroDot k]
    linarith
  rw [hConst i, hConst j]

end Dao.Analysis.Geometry.SubspaceNonConcentration
