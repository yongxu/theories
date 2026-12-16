import ConstructiveSynthesis.APSSelfGeneration
import Mathlib.Tactic

/-!
# General Discounted Repeated-Game Folk Theorem (`ConstructiveSynthesis.GeneralFolkTheorem`)

Reuses the Abreu–Pearce–Stacchetti (`apsOp`, `SelfGenSet`, `aps_self_generation_extracts_ppe`)
machinery of `ConstructiveSynthesis.APSSelfGeneration` to establish:

1. **Perfect-Monitoring Embedding (`folk_StageGame`, `folk_perfectGame`):**
   Embeds any finite `n`-player stage game into `PublicGame n A (∀ i, A i)` via Dirac action-profile
   public signals (`folk_diracDist`).
2. **Fudenberg–Maskin (1986) Full-Dimensionality Stick-and-Carrot Self-Generation
   (`folk_fudenberg_maskin_self_generating`):**
   Given a target profile `aStar` (realizing `vStar`), player-specific minimax punishment profiles
   `punish i`, and finite carrot cycles `carrot i` satisfying strict individual rationality and
   full-dimensionality player separation (`carrotAvg j j < carrotAvg i j` for `i ≠ j` and
   `m i < carrotAvg i i < vStar i`), there exist a stick duration `L > 0` and discount threshold
   `δ₀ < 1` such that for every `δ ∈ (δ₀, 1)`, the finite stick-and-carrot value set
   `folk_stickCarrotSet` (containing `vStar` and the player carrot vectors) is self-generating:
   `W ⊆ apsOp (folk_perfectGame S δ) 1 W`.
3. **PPE Strategy Extraction (`folk_fudenberg_maskin_ppe`):**
   Directly invokes `aps_self_generation_extracts_ppe` to extract a genuine repeated-game
   Public Perfect Equilibrium `(σ, V)` realizing `V [] = vStar` with `∀ h, V h ∈ W`.
4. **Low-Discount Impossibility Wall (`folk_low_discount_impossible_wall`):**
   On the 2-player Prisoner's Dilemma (`gc2Game` at `γ = 0`), whenever `δ < g / (1 + g)`,
   no Public Perfect Equilibrium realizes mutual cooperation `(1, 1)` and every PPE has total
   value `< 2`.
-/

namespace ConstructiveSynthesis.Folk

open scoped BigOperators
open Classical
open ConstructiveSynthesis.APS

/-! ## Part 1: Perfect-Monitoring Stage-Game Embedding -/

/-- Dirac distribution on a finite type `Y` concentrated at `y₀`. -/
noncomputable def folk_diracDist {Y : Type*} [Fintype Y] (y₀ : Y) :
    ObservationalFidelity.FinDist Y where
  w y := if y = y₀ then 1 else 0
  nonneg y := by split_ifs <;> norm_num
  sum_eq_one := by simp

/-- Expectation against `folk_diracDist y₀` evaluates `f` at `y₀`. -/
theorem folk_sum_diracDist_mul {Y : Type*} [Fintype Y] (y₀ : Y) (f : Y → ℝ) :
    ∑ y : Y, (folk_diracDist y₀).w y * f y = f y₀ := by
  simp [folk_diracDist]

/-- Finite `n`-player stage game with uniformly bounded stage returns. -/
structure folk_StageGame (n : ℕ) (A : Fin n → Type)
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] where
  bound : ℝ
  hbound : 0 ≤ bound
  stageReturn : Fin n → (∀ i, A i) → ℝ
  hstageBound : ∀ i a, |stageReturn i a| ≤ bound

/-- Perfect-monitoring discounted repeated game induced by stage game `S` at discount `δ ∈ (0, 1)`. -/
noncomputable def folk_perfectGame {n : ℕ} {A : Fin n → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (S : folk_StageGame n A) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    PublicGame n A (∀ i, A i) where
  δ := δ
  hδ0 := hδ0
  hδ1 := hδ1
  bound := S.bound
  hbound := S.hbound
  stageReturn := S.stageReturn
  hstageBound := S.hstageBound
  sigDist := fun a => folk_diracDist a

/-- Under perfect monitoring, `evalReturn` simplifies to `(1 - δ) * stageReturn + δ * (w a)`. -/
theorem folk_evalReturn_perfect {n : ℕ} {A : Fin n → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (S : folk_StageGame n A) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (a : ∀ i, A i) (w : (∀ i, A i) → BoxVec n (folk_perfectGame S δ hδ0 hδ1).bound)
    (i : Fin n) :
    evalReturn (folk_perfectGame S δ hδ0 hδ1) a w i =
      (1 - δ) * S.stageReturn i a + δ * (w a).1 i := by
  unfold evalReturn folk_perfectGame
  dsimp
  rw [folk_sum_diracDist_mul]

/-- First coordinate index where public signal `y` differs from prescribed profile `a`, if any. -/
noncomputable def folk_firstDiff {n : ℕ} {A : Fin n → Type}
    (a y : ∀ i, A i) : Option (Fin n) :=
  (List.finRange n).find? (fun k => decide (y k ≠ a k))

/-- On-path action profile `a` has no deviation coordinate. -/
theorem folk_firstDiff_self {n : ℕ} {A : Fin n → Type} (a : ∀ i, A i) :
    folk_firstDiff a a = none := by
  unfold folk_firstDiff
  rw [List.find?_eq_none]
  intro k _
  simp

/-- A unilateral deviation `Function.update a k a'` with `a' ≠ a k` identifies `some k`. -/
theorem folk_firstDiff_update {n : ℕ} {A : Fin n → Type}
    {a : ∀ i, A i} {k : Fin n} {a' : A k} (hne : a' ≠ a k) :
    folk_firstDiff a (Function.update a k a') = some k := by
  cases h : folk_firstDiff a (Function.update a k a') with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp h k (List.mem_finRange k)
    simp [hne] at hnone
  | some j =>
    have hj := List.find?_some h
    simp only [decide_eq_true_eq] at hj
    by_cases hjk : j = k
    · rw [hjk]
    · exfalso
      exact hj (Function.update_of_ne hjk a' a)

/-! ## Part 2: Full-Dimensionality Stick-and-Carrot Specification & Discounted Cycles -/

/-- Fudenberg–Maskin full-dimensionality stick-and-carrot data on a stage game `S`. -/
structure folk_FullDimSpec {n : ℕ} {A : Fin n → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (S : folk_StageGame n A) where
  aStar : ∀ i, A i
  punish : Fin n → (∀ j, A j)
  hPunishBR : ∀ i (a' : A i),
    S.stageReturn i (Function.update (punish i) i a') ≤ S.stageReturn i (punish i)
  M : Fin n → ℕ
  hM : ∀ i, 0 < M i
  carrot : ∀ i, Fin (M i) → (∀ j, A j)
  hCarrotIR : ∀ i,
    S.stageReturn i (punish i) <
      (∑ r : Fin (M i), S.stageReturn i (carrot i r)) / (M i : ℝ)
  hCarrotBelow : ∀ i,
    (∑ r : Fin (M i), S.stageReturn i (carrot i r)) / (M i : ℝ) <
      S.stageReturn i aStar
  hFullDim : ∀ i j, i ≠ j →
    (∑ r : Fin (M j), S.stageReturn j (carrot j r)) / (M j : ℝ) <
      (∑ r : Fin (M i), S.stageReturn j (carrot i r)) / (M i : ℝ)

/-- Target value vector `v*` inside the invariant hypercube `BoxVec n S.bound`. -/
def folk_vStarVec {n : ℕ} {A : Fin n → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (S : folk_StageGame n A) (D : folk_FullDimSpec S) : BoxVec n S.bound :=
  ⟨fun i => S.stageReturn i D.aStar, fun i => S.hstageBound i D.aStar⟩

/-- Time-average carrot value `w̄^i_j` for player `j` during player `i`'s carrot cycle. -/
noncomputable def folk_carrotAvg {n : ℕ} {A : Fin n → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (S : folk_StageGame n A) (D : folk_FullDimSpec S) (i j : Fin n) : ℝ :=
  (∑ r : Fin (D.M i), S.stageReturn j (D.carrot i r)) / (D.M i : ℝ)

/-- Cyclic index advance `(r + k) mod M` in `Fin M`. -/
def folk_stepIdx {M : ℕ} (hM : 0 < M) (r : Fin M) (k : ℕ) : Fin M :=
  ⟨(r.1 + k) % M, Nat.mod_lt _ hM⟩

/-- `folk_stepIdx` at step `0` is the identity. -/
theorem folk_stepIdx_zero {M : ℕ} (hM : 0 < M) (r : Fin M) :
    folk_stepIdx hM r 0 = r := by
  ext
  simp [folk_stepIdx, Nat.mod_eq_of_lt r.2]

/-- `folk_stepIdx` at step `M` returns to `r`. -/
theorem folk_stepIdx_period {M : ℕ} (hM : 0 < M) (r : Fin M) :
    folk_stepIdx hM r M = r := by
  ext
  simp [folk_stepIdx, Nat.mod_eq_of_lt r.2]

/-- `folk_stepIdx` advances by `1` cleanly. -/
theorem folk_stepIdx_succ {M : ℕ} (hM : 0 < M) (r : Fin M) (k : ℕ) :
    folk_stepIdx hM (folk_stepIdx hM r 1) k = folk_stepIdx hM r (k + 1) := by
  ext
  simp only [folk_stepIdx, Nat.mod_add_mod]
  congr 1
  omega

/-- Finite geometric sum `∑ k : Fin M, δ ^ k`. -/
noncomputable def folk_geomSum (M : ℕ) (δ : ℝ) : ℝ :=
  ∑ k : Fin M, δ ^ k.1

/-- For `M > 0` and `δ ∈ (0, 1)`, `1 ≤ folk_geomSum M δ ≤ M`. -/
theorem folk_geomSum_bounds {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 ≤ folk_geomSum M δ ∧ folk_geomSum M δ ≤ (M : ℝ) := by
  constructor
  · have h0 : (⟨0, hM⟩ : Fin M) ∈ Finset.univ := Finset.mem_univ _
    have hle := Finset.single_le_sum (f := fun k : Fin M => δ ^ k.1)
      (fun k _ => pow_nonneg hδ0.le k.1) h0
    simpa [folk_geomSum] using hle
  · calc folk_geomSum M δ
        = ∑ k : Fin M, δ ^ k.1 := rfl
      _ ≤ ∑ _k : Fin M, (1 : ℝ) := Finset.sum_le_sum fun k _ => pow_le_one₀ hδ0.le hδ1.le
      _ = (M : ℝ) := by simp

/-- Geometric sum identity `folk_geomSum M δ * (1 - δ) = 1 - δ ^ M`. -/
theorem folk_geomSum_mul_neg (M : ℕ) (δ : ℝ) :
    folk_geomSum M δ * (1 - δ) = 1 - δ ^ M := by
  unfold folk_geomSum
  rw [Fin.sum_univ_eq_sum_range, geom_sum_mul_neg]

/-- Elementary bound `1 - δ ^ k ≤ k * (1 - δ)` for `0 ≤ δ ≤ 1`. -/
theorem folk_one_sub_pow_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (k : ℕ) :
    1 - δ ^ k ≤ (k : ℝ) * (1 - δ) := by
  rw [← geom_sum_mul_neg δ k]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hδ1)
  calc ∑ j ∈ Finset.range k, δ ^ j
      ≤ ∑ _j ∈ Finset.range k, (1 : ℝ) := Finset.sum_le_sum fun j _ => pow_le_one₀ hδ0 hδ1
    _ = (k : ℝ) := by simp

/-- Bernoulli inequality `1 - k * (1 - δ) ≤ δ ^ k` for `0 ≤ δ ≤ 1`. -/
theorem folk_bernoulli_pow_ge {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * (1 - δ) ≤ δ ^ k := by
  have h := folk_one_sub_pow_le hδ0 hδ1 k
  linarith

/-- Discounted cyclic continuation coordinate for carrot phase `r` of player `i`. -/
noncomputable def folk_carrotCoord {n : ℕ} {A : Fin n → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (S : folk_StageGame n A) (D : folk_FullDimSpec S)
    (δ : ℝ) (i : Fin n) (r : Fin (D.M i)) (j : Fin n) : ℝ :=
  (folk_geomSum (D.M i) δ)⁻¹ *
    ∑ k : Fin (D.M i), δ ^ k.1 * S.stageReturn j (D.carrot i (folk_stepIdx (D.hM i) r k.1))

/-- Every discounted carrot coordinate stays within `[-S.bound, S.bound]`. -/
theorem folk_carrotCoord_abs_le {n : ℕ} {A : Fin n → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (S : folk_StageGame n A) (D : folk_FullDimSpec S)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : Fin n) (r : Fin (D.M i)) (j : Fin n) :
    |folk_carrotCoord S D δ i r j| ≤ S.bound := by
  unfold folk_carrotCoord
  have hG := (folk_geomSum_bounds (D.hM i) hδ0 hδ1).1
  have hGpos : 0 < folk_geomSum (D.M i) δ := by linarith
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hGpos.le)]
  have hsum :
      |∑ k : Fin (D.M i), δ ^ k.1 * S.stageReturn j (D.carrot i (folk_stepIdx (D.hM i) r k.1))| ≤
        folk_geomSum (D.M i) δ * S.bound := by
    calc |∑ k : Fin (D.M i), δ ^ k.1 * S.stageReturn j (D.carrot i (folk_stepIdx (D.hM i) r k.1))|
        ≤ ∑ k : Fin (D.M i),
            |δ ^ k.1 * S.stageReturn j (D.carrot i (folk_stepIdx (D.hM i) r k.1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin (D.M i),
            δ ^ k.1 * |S.stageReturn j (D.carrot i (folk_stepIdx (D.hM i) r k.1))| := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hδ0.le k.1)]
      _ ≤ ∑ k : Fin (D.M i), δ ^ k.1 * S.bound :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (S.hstageBound j _) (pow_nonneg hδ0.le k.1)
      _ = folk_geomSum (D.M i) δ * S.bound := (Finset.sum_mul _ _ _).symm
  calc (folk_geomSum (D.M i) δ)⁻¹ *
        |∑ k : Fin (D.M i), δ ^ k.1 * S.stageReturn j (D.carrot i (folk_stepIdx (D.hM i) r k.1))|
      ≤ (folk_geomSum (D.M i) δ)⁻¹ * (folk_geomSum (D.M i) δ * S.bound) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hGpos.le)
    _ = S.bound := by rw [← mul_assoc, inv_mul_cancel₀ hGpos.ne', one_mul]

/-- Packaged carrot vector `BoxVec` at phase `r` of player `i`'s carrot cycle. -/
noncomputable def folk_carrotVec {n : ℕ} {A : Fin n → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (S : folk_StageGame n A) (D : folk_FullDimSpec S)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : Fin n) (r : Fin (D.M i)) :
    BoxVec n S.bound :=
  ⟨fun j => folk_carrotCoord S D δ i r j, folk_carrotCoord_abs_le S D hδ0 hδ1 i r⟩

/-- Exact Bellman recursion for `folk_carrotCoord` along `r ↦ folk_stepIdx (D.hM i) r 1`. -/
theorem folk_carrotCoord_bellman {n : ℕ} {A : Fin n → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (S : folk_StageGame n A) (D : folk_FullDimSpec S)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : Fin n) (r : Fin (D.M i)) (j : Fin n) :
    folk_carrotCoord S D δ i r j =
      (1 - δ) * S.stageReturn j (D.carrot i r) +
        δ * folk_carrotCoord S D δ i (folk_stepIdx (D.hM i) r 1) j := by
  let f : ℕ → ℝ := fun k => S.stageReturn j (D.carrot i (folk_stepIdx (D.hM i) r k))
  have hf0 : f 0 = S.stageReturn j (D.carrot i r) := by
    simp [f, folk_stepIdx_zero]
  have hfM : f (D.M i) = f 0 := by
    dsimp [f]
    rw [folk_stepIdx_period (D.hM i) r, folk_stepIdx_zero (D.hM i) r]
  have h1 : ∑ k ∈ Finset.range (D.M i + 1), δ ^ k * f k =
      f 0 + ∑ k ∈ Finset.range (D.M i), δ ^ (k + 1) * f (k + 1) := by
    rw [Finset.sum_range_succ', pow_zero, one_mul, add_comm]
  have h2 : ∑ k ∈ Finset.range (D.M i + 1), δ ^ k * f k =
      (∑ k ∈ Finset.range (D.M i), δ ^ k * f k) + δ ^ (D.M i) * f (D.M i) :=
    Finset.sum_range_succ (fun k => δ ^ k * f k) (D.M i)
  have hshift :
      ∑ k ∈ Finset.range (D.M i), δ ^ (k + 1) * f (k + 1) =
        δ * ∑ k ∈ Finset.range (D.M i), δ ^ k * f (k + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ']
    ring
  have hsumEq :
      ∑ k ∈ Finset.range (D.M i), δ ^ k * f k =
        (1 - δ ^ (D.M i)) * f 0 + δ * ∑ k ∈ Finset.range (D.M i), δ ^ k * f (k + 1) := by
    rw [hshift] at h1
    rw [hfM] at h2
    linarith
  have hLHS :
      ∑ k : Fin (D.M i), δ ^ k.1 * S.stageReturn j (D.carrot i (folk_stepIdx (D.hM i) r k.1)) =
        ∑ k ∈ Finset.range (D.M i), δ ^ k * f k := by
    rw [Fin.sum_univ_eq_sum_range (fun k => δ ^ k * f k) (D.M i)]
  have hRHS :
      ∑ k : Fin (D.M i), δ ^ k.1 *
          S.stageReturn j (D.carrot i (folk_stepIdx (D.hM i) (folk_stepIdx (D.hM i) r 1) k.1)) =
        ∑ k ∈ Finset.range (D.M i), δ ^ k * f (k + 1) := by
    have hcongr : ∀ k : Fin (D.M i),
        δ ^ k.1 * S.stageReturn j
          (D.carrot i (folk_stepIdx (D.hM i) (folk_stepIdx (D.hM i) r 1) k.1)) =
        δ ^ k.1 * f (k.1 + 1) := by
      intro k
      dsimp [f]
      rw [folk_stepIdx_succ]
    simp_rw [hcongr]
    rw [Fin.sum_univ_eq_sum_range (fun k => δ ^ k * f (k + 1)) (D.M i)]
  have hGpos : 0 < folk_geomSum (D.M i) δ := by
    linarith [(folk_geomSum_bounds (D.hM i) hδ0 hδ1).1]
  have hGmul : (folk_geomSum (D.M i) δ)⁻¹ * (1 - δ ^ (D.M i)) = 1 - δ := by
    rw [← folk_geomSum_mul_neg (D.M i) δ, ← mul_assoc, inv_mul_cancel₀ hGpos.ne', one_mul]
  unfold folk_carrotCoord
  rw [hLHS, hRHS, hsumEq, mul_add, ← mul_assoc, hGmul, hf0]
  ring

/-- Cyclic sum invariance for `folk_carrotAvg`. -/
theorem folk_carrot_sum_shift {n : ℕ} {A : Fin n → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (S : folk_StageGame n A) (D : folk_FullDimSpec S)
    (i : Fin n) (r : Fin (D.M i)) (j : Fin n) :
    ∑ k : Fin (D.M i), S.stageReturn j (D.carrot i (folk_stepIdx (D.hM i) r k.1)) =
      ∑ k : Fin (D.M i), S.stageReturn j (D.carrot i k) := by
  letI : NeZero (D.M i) := ⟨(D.hM i).ne'⟩
  refine Fintype.sum_equiv (Equiv.addLeft r) _ _ fun k => ?_
  have hidx : folk_stepIdx (D.hM i) r k.1 = (Equiv.addLeft r) k := by
    ext
    simp [folk_stepIdx, Fin.val_add, Equiv.coe_addLeft]
  rw [hidx]

/-- Quantitative `O(1 - δ)` closeness of discounted carrot coordinates to `folk_carrotAvg`. -/
theorem folk_carrotCoord_sub_avg_le {n : ℕ} {A : Fin n → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (S : folk_StageGame n A) (D : folk_FullDimSpec S)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : Fin n) (r : Fin (D.M i)) (j : Fin n) :
    |folk_carrotCoord S D δ i r j - folk_carrotAvg S D i j| ≤
      2 * (D.M i : ℝ) ^ 2 * S.bound * (1 - δ) := by
  have hB : 0 ≤ S.bound := S.hbound
  have hMpos : (0 : ℝ) < (D.M i : ℝ) := Nat.cast_pos.mpr (D.hM i)
  have hG := folk_geomSum_bounds (D.hM i) hδ0 hδ1
  have hSpos : 0 < folk_geomSum (D.M i) δ := by linarith [hG.1]
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
  let Uδ := ∑ k : Fin (D.M i),
    δ ^ k.1 * S.stageReturn j (D.carrot i (folk_stepIdx (D.hM i) r k.1))
  let U1 := ∑ k : Fin (D.M i),
    S.stageReturn j (D.carrot i (folk_stepIdx (D.hM i) r k.1))
  have hMS_nonneg : 0 ≤ (D.M i : ℝ) - folk_geomSum (D.M i) δ := sub_nonneg.mpr hG.2
  have hMS : (D.M i : ℝ) - folk_geomSum (D.M i) δ ≤ (D.M i : ℝ) ^ 2 * (1 - δ) := by
    have hsub : (D.M i : ℝ) - folk_geomSum (D.M i) δ =
        ∑ k : Fin (D.M i), (1 - δ ^ k.1) := by
      simp [folk_geomSum, Finset.sum_sub_distrib]
    rw [hsub]
    calc ∑ k : Fin (D.M i), (1 - δ ^ k.1)
        ≤ ∑ k : Fin (D.M i), (k.1 : ℝ) * (1 - δ) :=
          Finset.sum_le_sum fun k _ => folk_one_sub_pow_le hδ0.le hδ1.le k.1
      _ ≤ ∑ _k : Fin (D.M i), (D.M i : ℝ) * (1 - δ) :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k.2.le) h1δ
      _ = (D.M i : ℝ) ^ 2 * (1 - δ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hUdiff : |Uδ - U1| ≤ (D.M i : ℝ) ^ 2 * S.bound * (1 - δ) := by
    have hsub : Uδ - U1 = ∑ k : Fin (D.M i),
        (δ ^ k.1 - 1) * S.stageReturn j (D.carrot i (folk_stepIdx (D.hM i) r k.1)) := by
      simp only [Uδ, U1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsub]
    calc |∑ k : Fin (D.M i), (δ ^ k.1 - 1) *
            S.stageReturn j (D.carrot i (folk_stepIdx (D.hM i) r k.1))|
        ≤ ∑ k : Fin (D.M i), |(δ ^ k.1 - 1) *
            S.stageReturn j (D.carrot i (folk_stepIdx (D.hM i) r k.1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin (D.M i), (1 - δ ^ k.1) *
            |S.stageReturn j (D.carrot i (folk_stepIdx (D.hM i) r k.1))| := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hle1 : δ ^ k.1 ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
          rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
      _ ≤ ∑ k : Fin (D.M i), (1 - δ ^ k.1) * S.bound :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (S.hstageBound j _) (sub_nonneg.mpr (pow_le_one₀ hδ0.le hδ1.le))
      _ = (∑ k : Fin (D.M i), (1 - δ ^ k.1)) * S.bound := (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ k : Fin (D.M i), (k.1 : ℝ) * (1 - δ) * S.bound := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun k _ => ?_
          exact mul_le_mul_of_nonneg_right (folk_one_sub_pow_le hδ0.le hδ1.le k.1) hB
      _ ≤ ∑ _k : Fin (D.M i), (D.M i : ℝ) * (1 - δ) * S.bound :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k.2.le) h1δ) hB
      _ = (D.M i : ℝ) ^ 2 * S.bound * (1 - δ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hU1_abs : |U1| ≤ (D.M i : ℝ) * S.bound := by
    calc |U1| ≤ ∑ k : Fin (D.M i), |S.stageReturn j (D.carrot i (folk_stepIdx (D.hM i) r k.1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin (D.M i), S.bound := Finset.sum_le_sum fun k _ => S.hstageBound j _
      _ = (D.M i : ℝ) * S.bound := by simp
  have hU1_eq : U1 = ∑ k : Fin (D.M i), S.stageReturn j (D.carrot i k) :=
    folk_carrot_sum_shift S D i r j
  have hAvg : folk_carrotAvg S D i j = U1 / (D.M i : ℝ) := by
    unfold folk_carrotAvg
    rw [hU1_eq]
  have hCoord : folk_carrotCoord S D δ i r j = Uδ / folk_geomSum (D.M i) δ := by
    unfold folk_carrotCoord
    rw [div_eq_inv_mul]
  rw [hCoord, hAvg]
  have hfrac : Uδ / folk_geomSum (D.M i) δ - U1 / (D.M i : ℝ) =
      ((D.M i : ℝ) * (Uδ - U1) + ((D.M i : ℝ) - folk_geomSum (D.M i) δ) * U1) /
        (folk_geomSum (D.M i) δ * (D.M i : ℝ)) := by
    field_simp [hSpos.ne', hMpos.ne']
    ring
  rw [hfrac, abs_div, abs_of_pos (mul_pos hSpos hMpos)]
  have hnum : |(D.M i : ℝ) * (Uδ - U1) + ((D.M i : ℝ) - folk_geomSum (D.M i) δ) * U1| ≤
      2 * (D.M i : ℝ) ^ 3 * S.bound * (1 - δ) := by
    have hA1 : |(D.M i : ℝ) * (Uδ - U1)| = (D.M i : ℝ) * |Uδ - U1| := by
      rw [abs_mul, abs_of_pos hMpos]
    have hA2 : |((D.M i : ℝ) - folk_geomSum (D.M i) δ) * U1| =
        ((D.M i : ℝ) - folk_geomSum (D.M i) δ) * |U1| := by
      rw [abs_mul, abs_of_nonneg hMS_nonneg]
    calc |(D.M i : ℝ) * (Uδ - U1) + ((D.M i : ℝ) - folk_geomSum (D.M i) δ) * U1|
        ≤ |(D.M i : ℝ) * (Uδ - U1)| + |((D.M i : ℝ) - folk_geomSum (D.M i) δ) * U1| :=
          abs_add_le _ _
      _ = (D.M i : ℝ) * |Uδ - U1| + ((D.M i : ℝ) - folk_geomSum (D.M i) δ) * |U1| := by
          rw [hA1, hA2]
      _ ≤ (D.M i : ℝ) * ((D.M i : ℝ) ^ 2 * S.bound * (1 - δ)) +
            ((D.M i : ℝ) ^ 2 * (1 - δ)) * ((D.M i : ℝ) * S.bound) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left hUdiff hMpos.le
          · exact mul_le_mul hMS hU1_abs (abs_nonneg _) (mul_nonneg (sq_nonneg _) h1δ)
      _ = 2 * (D.M i : ℝ) ^ 3 * S.bound * (1 - δ) := by ring
  have hden : (D.M i : ℝ) ≤ folk_geomSum (D.M i) δ * (D.M i : ℝ) := by
    calc (D.M i : ℝ) = 1 * (D.M i : ℝ) := (one_mul _).symm
      _ ≤ folk_geomSum (D.M i) δ * (D.M i : ℝ) := mul_le_mul_of_nonneg_right hG.1 hMpos.le
  have hnum_nonneg : 0 ≤ 2 * (D.M i : ℝ) ^ 3 * S.bound * (1 - δ) := by
    positivity
  calc |(D.M i : ℝ) * (Uδ - U1) + ((D.M i : ℝ) - folk_geomSum (D.M i) δ) * U1| /
        (folk_geomSum (D.M i) δ * (D.M i : ℝ))
      ≤ (2 * (D.M i : ℝ) ^ 3 * S.bound * (1 - δ)) /
          (folk_geomSum (D.M i) δ * (D.M i : ℝ)) :=
        div_le_div_of_nonneg_right hnum (mul_pos hSpos hMpos).le
    _ ≤ (2 * (D.M i : ℝ) ^ 3 * S.bound * (1 - δ)) / (D.M i : ℝ) :=
        div_le_div_of_nonneg_left hnum_nonneg hMpos hden
    _ = 2 * (D.M i : ℝ) ^ 2 * S.bound * (1 - δ) := by
        have hpow : 2 * (D.M i : ℝ) ^ 3 * S.bound * (1 - δ) =
            (2 * (D.M i : ℝ) ^ 2 * S.bound * (1 - δ)) * (D.M i : ℝ) := by ring
        rw [hpow, mul_div_cancel_right₀ _ hMpos.ne']

/-- Recursive `s`-step stick-then-carrot state for player `i`: `0` plays the carrot entry,
    `s + 1` plays one period of minimax `D.punish i` and continues to step `s`. -/
noncomputable def folk_stickStep {n : ℕ} {A : Fin n → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (S : folk_StageGame n A) (D : folk_FullDimSpec S)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : Fin n) : ℕ → BoxVec n S.bound
  | 0 => folk_carrotVec S D δ hδ0 hδ1 i ⟨0, D.hM i⟩
  | s + 1 =>
    evalReturnBox (folk_perfectGame S δ hδ0 hδ1) (D.punish i)
      (fun _ => folk_stickStep S D δ hδ0 hδ1 i s)

/-- Closed-form value of `folk_stickStep` after `s` remaining stick periods. -/
theorem folk_stickStep_coord {n : ℕ} {A : Fin n → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (S : folk_StageGame n A) (D : folk_FullDimSpec S)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : Fin n) (s : ℕ) (j : Fin n) :
    (folk_stickStep S D δ hδ0 hδ1 i s).1 j =
      (1 - δ ^ s) * S.stageReturn j (D.punish i) +
        δ ^ s * (folk_carrotVec S D δ hδ0 hδ1 i ⟨0, D.hM i⟩).1 j := by
  induction s with
  | zero => simp [folk_stickStep]
  | succ s ih =>
    unfold folk_stickStep evalReturnBox
    dsimp
    rw [folk_evalReturn_perfect, ih, pow_succ']
    ring

/-- Quantitative `O(1 - δ)` closeness of `folk_stickStep` (`s ≤ L`) to `folk_carrotAvg`. -/
theorem folk_stickStep_sub_avg_le {n : ℕ} {A : Fin n → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (S : folk_StageGame n A) (D : folk_FullDimSpec S)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : Fin n) {s L : ℕ} (hs : s ≤ L) (j : Fin n) :
    |(folk_stickStep S D δ hδ0 hδ1 i s).1 j - folk_carrotAvg S D i j| ≤
      (2 * (L : ℝ) * S.bound + 2 * (D.M i : ℝ) ^ 2 * S.bound) * (1 - δ) := by
  rw [folk_stickStep_coord]
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
  have hpow1 : 0 ≤ 1 - δ ^ s := sub_nonneg.mpr (pow_le_one₀ hδ0.le hδ1.le)
  have hdiff1 :
      |(1 - δ ^ s) * S.stageReturn j (D.punish i) +
          δ ^ s * (folk_carrotVec S D δ hδ0 hδ1 i ⟨0, D.hM i⟩).1 j -
          (folk_carrotVec S D δ hδ0 hδ1 i ⟨0, D.hM i⟩).1 j| ≤
        2 * (L : ℝ) * S.bound * (1 - δ) := by
    have hrew :
        (1 - δ ^ s) * S.stageReturn j (D.punish i) +
            δ ^ s * (folk_carrotVec S D δ hδ0 hδ1 i ⟨0, D.hM i⟩).1 j -
            (folk_carrotVec S D δ hδ0 hδ1 i ⟨0, D.hM i⟩).1 j =
          (1 - δ ^ s) * (S.stageReturn j (D.punish i) -
            (folk_carrotVec S D δ hδ0 hδ1 i ⟨0, D.hM i⟩).1 j) := by
      ring
    rw [hrew, abs_mul, abs_of_nonneg hpow1]
    have hbd : |S.stageReturn j (D.punish i) -
        (folk_carrotVec S D δ hδ0 hδ1 i ⟨0, D.hM i⟩).1 j| ≤ 2 * S.bound := by
      calc |S.stageReturn j (D.punish i) -
              (folk_carrotVec S D δ hδ0 hδ1 i ⟨0, D.hM i⟩).1 j|
          ≤ |S.stageReturn j (D.punish i)| +
              |(folk_carrotVec S D δ hδ0 hδ1 i ⟨0, D.hM i⟩).1 j| := abs_sub _ _
        _ ≤ S.bound + S.bound :=
            add_le_add (S.hstageBound j _) ((folk_carrotVec S D δ hδ0 hδ1 i ⟨0, D.hM i⟩).2 j)
        _ = 2 * S.bound := by ring
    have hpowLe : 1 - δ ^ s ≤ (L : ℝ) * (1 - δ) :=
      (folk_one_sub_pow_le hδ0.le hδ1.le s).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) h1δ)
    calc (1 - δ ^ s) * |S.stageReturn j (D.punish i) -
            (folk_carrotVec S D δ hδ0 hδ1 i ⟨0, D.hM i⟩).1 j|
        ≤ ((L : ℝ) * (1 - δ)) * (2 * S.bound) :=
          mul_le_mul hpowLe hbd (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) h1δ)
      _ = 2 * (L : ℝ) * S.bound * (1 - δ) := by ring
  have hdiff2 :
      |(folk_carrotVec S D δ hδ0 hδ1 i ⟨0, D.hM i⟩).1 j - folk_carrotAvg S D i j| ≤
        2 * (D.M i : ℝ) ^ 2 * S.bound * (1 - δ) :=
    folk_carrotCoord_sub_avg_le S D hδ0 hδ1 i ⟨0, D.hM i⟩ j
  calc |(1 - δ ^ s) * S.stageReturn j (D.punish i) +
          δ ^ s * (folk_carrotVec S D δ hδ0 hδ1 i ⟨0, D.hM i⟩).1 j - folk_carrotAvg S D i j|
      ≤ |(1 - δ ^ s) * S.stageReturn j (D.punish i) +
            δ ^ s * (folk_carrotVec S D δ hδ0 hδ1 i ⟨0, D.hM i⟩).1 j -
            (folk_carrotVec S D δ hδ0 hδ1 i ⟨0, D.hM i⟩).1 j| +
          |(folk_carrotVec S D δ hδ0 hδ1 i ⟨0, D.hM i⟩).1 j - folk_carrotAvg S D i j| :=
        abs_sub_le _ _ _
    _ ≤ 2 * (L : ℝ) * S.bound * (1 - δ) + 2 * (D.M i : ℝ) ^ 2 * S.bound * (1 - δ) :=
        add_le_add hdiff1 hdiff2
    _ = (2 * (L : ℝ) * S.bound + 2 * (D.M i : ℝ) ^ 2 * S.bound) * (1 - δ) := by ring

/-! ## Part 3: Finite Stick-and-Carrot Self-Generating Set & PPE Extraction -/

/-- Finite stick-and-carrot value set `W` containing `v*` (`folk_vStarVec`), the carrot cycle
    states `folk_carrotVec`, and the `L`-step minimax stick states `folk_stickStep`. -/
def folk_stickCarrotSet {n : ℕ} {A : Fin n → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (S : folk_StageGame n A) (D : folk_FullDimSpec S)
    (L : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) : Set (BoxVec n S.bound) :=
  { v | v = folk_vStarVec S D } ∪
    { v | ∃ (i : Fin n) (r : Fin (D.M i)), v = folk_carrotVec S D δ hδ0 hδ1 i r } ∪
    { v | ∃ (i : Fin n) (s : Fin L), v = folk_stickStep S D δ hδ0 hδ1 i (s.1 + 1) }

/-- `folk_stickCarrotSet` is finite for every `L` and `δ ∈ (0, 1)`. -/
theorem folk_stickCarrotSet_finite {n : ℕ} {A : Fin n → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (S : folk_StageGame n A) (D : folk_FullDimSpec S)
    (L : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (folk_stickCarrotSet S D L δ hδ0 hδ1).Finite := by
  refine ((Set.finite_singleton (folk_vStarVec S D)).union ?_).union ?_
  · have hEq :
        { v : BoxVec n S.bound | ∃ (i : Fin n) (r : Fin (D.M i)),
            v = folk_carrotVec S D δ hδ0 hδ1 i r } =
          Set.range (fun p : (i : Fin n) × Fin (D.M i) =>
            folk_carrotVec S D δ hδ0 hδ1 p.1 p.2) := by
      ext v
      simp [eq_comm]
    rw [hEq]
    exact Set.finite_range _
  · have hEq :
        { v : BoxVec n S.bound | ∃ (i : Fin n) (s : Fin L),
            v = folk_stickStep S D δ hδ0 hδ1 i (s.1 + 1) } =
          Set.range (fun p : Fin n × Fin L =>
            folk_stickStep S D δ hδ0 hδ1 p.1 (p.2.1 + 1)) := by
      ext v
      simp [eq_comm]
    rw [hEq]
    exact Set.finite_range _

/-- `v*` (`folk_vStarVec`) belongs to `folk_stickCarrotSet`. -/
theorem folk_vStar_mem_stickCarrotSet {n : ℕ} {A : Fin n → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (S : folk_StageGame n A) (D : folk_FullDimSpec S)
    (L : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    folk_vStarVec S D ∈ folk_stickCarrotSet S D L δ hδ0 hδ1 :=
  Or.inl (Or.inl rfl)

/-- Every carrot vector `w^i` belongs to `folk_stickCarrotSet`. -/
theorem folk_carrot_mem_stickCarrotSet {n : ℕ} {A : Fin n → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (S : folk_StageGame n A) (D : folk_FullDimSpec S)
    (L : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : Fin n) (r : Fin (D.M i)) :
    folk_carrotVec S D δ hδ0 hδ1 i r ∈ folk_stickCarrotSet S D L δ hδ0 hδ1 :=
  Or.inl (Or.inr ⟨i, r, rfl⟩)

/-- `folk_stickStep` at `s ≤ L` belongs to `folk_stickCarrotSet` (using `carrotVec i 0` at `s = 0`). -/
theorem folk_stickStep_mem_stickCarrotSet {n : ℕ} {A : Fin n → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (S : folk_StageGame n A) (D : folk_FullDimSpec S)
    {L : ℕ} (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : Fin n) {s : ℕ} (hs : s ≤ L) :
    folk_stickStep S D δ hδ0 hδ1 i s ∈ folk_stickCarrotSet S D L δ hδ0 hδ1 := by
  cases s with
  | zero =>
    exact folk_carrot_mem_stickCarrotSet S D L δ hδ0 hδ1 i ⟨0, D.hM i⟩
  | succ s' =>
    exact Or.inr ⟨i, ⟨s', Nat.lt_of_succ_le hs⟩, rfl⟩

/-- Helper: APS decomposition for the target state `folk_vStarVec`. -/
theorem folk_vStar_in_apsOp {n : ℕ} {A : Fin n → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (S : folk_StageGame n A) (D : folk_FullDimSpec S)
    {L : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδ34 : (3 / 4 : ℝ) ≤ δ)
    (hgap : ∀ k : Fin n,
      (2 * (L : ℝ) * S.bound + 2 * (D.M k : ℝ) ^ 2 * S.bound + 4 * S.bound + 1) * (1 - δ) ≤
        (S.stageReturn k D.aStar - folk_carrotAvg S D k k) / 2) :
    folk_vStarVec S D ∈
      apsOp (folk_perfectGame S δ hδ0 hδ1) 1 (folk_stickCarrotSet S D L δ hδ0 hδ1) := by
  let G := folk_perfectGame S δ hδ0 hδ1
  let W := folk_stickCarrotSet S D L δ hδ0 hδ1
  let w : (∀ j, A j) → BoxVec n G.bound := fun y =>
    Option.elim (folk_firstDiff D.aStar y) (folk_vStarVec S D)
      (fun k => folk_stickStep S D δ hδ0 hδ1 k L)
  have hw_mem : ∀ y, w y ∈ W := by
    intro y
    dsimp [w]
    cases folk_firstDiff D.aStar y with
    | none => exact folk_vStar_mem_stickCarrotSet S D L δ hδ0 hδ1
    | some k => exact folk_stickStep_mem_stickCarrotSet S D δ hδ0 hδ1 k (le_refl L)
  have hw0 : w D.aStar = folk_vStarVec S D := by simp [w, folk_firstDiff_self]
  have hbell : ∀ j, (folk_vStarVec S D).1 j = evalReturn G D.aStar w j := by
    intro j
    rw [folk_evalReturn_perfect, hw0]
    change S.stageReturn j D.aStar =
      (1 - δ) * S.stageReturn j D.aStar + δ * S.stageReturn j D.aStar
    ring
  have hU : UnilateralIC G D.aStar w := by
    intro k a'
    rw [folk_evalReturn_perfect, folk_evalReturn_perfect, hw0]
    by_cases ha : a' = D.aStar k
    · subst ha
      simp [Function.update_eq_self, hw0]
    · have hwdev : w (Function.update D.aStar k a') = folk_stickStep S D δ hδ0 hδ1 k L := by
        simp [w, folk_firstDiff_update ha]
      rw [hwdev]
      have hB : 0 ≤ S.bound := S.hbound
      have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
      have hstDiff : S.stageReturn k (Function.update D.aStar k a') -
          S.stageReturn k D.aStar ≤ 2 * S.bound := by
        have h1 := (abs_le.mp (S.hstageBound k (Function.update D.aStar k a'))).2
        have h2 := (abs_le.mp (S.hstageBound k D.aStar)).1
        linarith
      have hstick := (abs_le.mp (folk_stickStep_sub_avg_le S D hδ0 hδ1 k (le_refl L) k)).2
      have hgk := hgap k
      have h4B : 4 * S.bound * (1 - δ) ≤
          (S.stageReturn k D.aStar - folk_carrotAvg S D k k) / 2 := by
        have hC : 4 * S.bound ≤
            2 * (L : ℝ) * S.bound + 2 * (D.M k : ℝ) ^ 2 * S.bound + 4 * S.bound + 1 := by
          have hL0 : 0 ≤ 2 * (L : ℝ) * S.bound := by positivity
          have hM0 : 0 ≤ 2 * (D.M k : ℝ) ^ 2 * S.bound := by positivity
          linarith
        exact (mul_le_mul_of_nonneg_right hC h1δ).trans hgk
      have hdiff_stick : (S.stageReturn k D.aStar - folk_carrotAvg S D k k) / 2 ≤
          S.stageReturn k D.aStar - (folk_stickStep S D δ hδ0 hδ1 k L).1 k := by
        have hC : (2 * (L : ℝ) * S.bound + 2 * (D.M k : ℝ) ^ 2 * S.bound) * (1 - δ) ≤
            (S.stageReturn k D.aStar - folk_carrotAvg S D k k) / 2 := by
          have hC0 : 2 * (L : ℝ) * S.bound + 2 * (D.M k : ℝ) ^ 2 * S.bound ≤
              2 * (L : ℝ) * S.bound + 2 * (D.M k : ℝ) ^ 2 * S.bound + 4 * S.bound + 1 := by
            linarith
          exact (mul_le_mul_of_nonneg_right hC0 h1δ).trans hgk
        linarith
      have h1 : (1 - δ) * (S.stageReturn k (Function.update D.aStar k a') - S.stageReturn k D.aStar) ≤
          (1 - δ) * (2 * S.bound) := mul_le_mul_of_nonneg_left hstDiff h1δ
      have h2 : (1 - δ) * (2 * S.bound) ≤
          δ * ((S.stageReturn k D.aStar - folk_carrotAvg S D k k) / 2) := by
        have hgap0 : 0 ≤ (S.stageReturn k D.aStar - folk_carrotAvg S D k k) / 2 := by
          have : 0 ≤ 4 * S.bound * (1 - δ) := by positivity
          linarith
        have hhalf : (1 - δ) * (2 * S.bound) ≤
            (3 / 4 : ℝ) * ((S.stageReturn k D.aStar - folk_carrotAvg S D k k) / 2) := by
          linarith
        exact hhalf.trans (mul_le_mul_of_nonneg_right hδ34 hgap0)
      have h3 : δ * ((S.stageReturn k D.aStar - folk_carrotAvg S D k k) / 2) ≤
          δ * (S.stageReturn k D.aStar - (folk_stickStep S D δ hδ0 hδ1 k L).1 k) :=
        mul_le_mul_of_nonneg_left hdiff_stick hδ0.le
      dsimp [folk_vStarVec]
      linarith
  exact ⟨D.aStar, w, hw_mem, hbell, hU, (coalitionStrongIC_one_iff_unilateralIC G D.aStar w).mpr hU⟩

/-- Helper: APS decomposition for carrot state `folk_carrotVec S D δ i r`. -/
theorem folk_carrot_in_apsOp {n : ℕ} {A : Fin n → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (S : folk_StageGame n A) (D : folk_FullDimSpec S)
    {L : ℕ} (hLpos : 0 < L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδ34 : (3 / 4 : ℝ) ≤ δ) (hδL34 : (3 / 4 : ℝ) ≤ δ ^ L)
    (hLbound : ∀ k : Fin n,
      4 * (2 * S.bound + 4 * (D.M k : ℝ) ^ 2 * S.bound + 1) ≤
        (L : ℝ) * (folk_carrotAvg S D k k - S.stageReturn k (D.punish k)))
    (hgap_ir : ∀ k : Fin n,
      2 * (D.M k : ℝ) ^ 2 * S.bound * (1 - δ) ≤
        (folk_carrotAvg S D k k - S.stageReturn k (D.punish k)) / 4)
    (hgap_pair : ∀ i j : Fin n, i ≠ j →
      (2 * (L : ℝ) * S.bound + 2 * (D.M i : ℝ) ^ 2 * S.bound +
          (2 * (L : ℝ) * S.bound + 2 * (D.M j : ℝ) ^ 2 * S.bound) + 4 * S.bound + 1) * (1 - δ) ≤
        (folk_carrotAvg S D i j - folk_carrotAvg S D j j) / 2)
    (i : Fin n) (r : Fin (D.M i)) :
    folk_carrotVec S D δ hδ0 hδ1 i r ∈
      apsOp (folk_perfectGame S δ hδ0 hδ1) 1 (folk_stickCarrotSet S D L δ hδ0 hδ1) := by
  let G := folk_perfectGame S δ hδ0 hδ1
  let W := folk_stickCarrotSet S D L δ hδ0 hδ1
  let nextR := folk_stepIdx (D.hM i) r 1
  let w : (∀ j, A j) → BoxVec n G.bound := fun y =>
    Option.elim (folk_firstDiff (D.carrot i r) y) (folk_carrotVec S D δ hδ0 hδ1 i nextR)
      (fun k => folk_stickStep S D δ hδ0 hδ1 k L)
  have hw_mem : ∀ y, w y ∈ W := by
    intro y
    dsimp [w]
    cases folk_firstDiff (D.carrot i r) y with
    | none => exact folk_carrot_mem_stickCarrotSet S D L δ hδ0 hδ1 i nextR
    | some k => exact folk_stickStep_mem_stickCarrotSet S D δ hδ0 hδ1 k (le_refl L)
  have hw0 : w (D.carrot i r) = folk_carrotVec S D δ hδ0 hδ1 i nextR := by
    simp [w, folk_firstDiff_self]
  have hbell : ∀ j, (folk_carrotVec S D δ hδ0 hδ1 i r).1 j = evalReturn G (D.carrot i r) w j := by
    intro j
    rw [folk_evalReturn_perfect, hw0]
    exact folk_carrotCoord_bellman S D hδ0 hδ1 i r j
  have hU : UnilateralIC G (D.carrot i r) w := by
    intro k a'
    rw [folk_evalReturn_perfect, folk_evalReturn_perfect, hw0]
    by_cases ha : a' = D.carrot i r k
    · subst ha
      simp [Function.update_eq_self, hw0]
    · have hwdev : w (Function.update (D.carrot i r) k a') = folk_stickStep S D δ hδ0 hδ1 k L := by
        simp [w, folk_firstDiff_update ha]
      rw [hwdev]
      have hB : 0 ≤ S.bound := S.hbound
      have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
      have hstDiff : S.stageReturn k (Function.update (D.carrot i r) k a') -
          S.stageReturn k (D.carrot i r) ≤ 2 * S.bound := by
        have h1 := (abs_le.mp (S.hstageBound k (Function.update (D.carrot i r) k a'))).2
        have h2 := (abs_le.mp (S.hstageBound k (D.carrot i r))).1
        linarith
      by_cases hki : k = i
      · subst hki
        let Ec := 2 * (D.M k : ℝ) ^ 2 * S.bound
        have hEc0 : 0 ≤ Ec := by positivity
        have hcoord : (folk_stickStep S D δ hδ0 hδ1 k L).1 k =
            (1 - δ ^ L) * S.stageReturn k (D.punish k) +
              δ ^ L * (folk_carrotVec S D δ hδ0 hδ1 k ⟨0, D.hM k⟩).1 k :=
          folk_stickStep_coord S D hδ0 hδ1 k L k
        have hphase :
            |(folk_carrotVec S D δ hδ0 hδ1 k nextR).1 k -
                (folk_carrotVec S D δ hδ0 hδ1 k ⟨0, D.hM k⟩).1 k| ≤
              2 * Ec * (1 - δ) := by
          have h1 := folk_carrotCoord_sub_avg_le S D hδ0 hδ1 k nextR k
          have h2 := folk_carrotCoord_sub_avg_le S D hδ0 hδ1 k ⟨0, D.hM k⟩ k
          calc |(folk_carrotVec S D δ hδ0 hδ1 k nextR).1 k -
                  (folk_carrotVec S D δ hδ0 hδ1 k ⟨0, D.hM k⟩).1 k|
              ≤ |(folk_carrotVec S D δ hδ0 hδ1 k nextR).1 k - folk_carrotAvg S D k k| +
                  |folk_carrotAvg S D k k - (folk_carrotVec S D δ hδ0 hδ1 k ⟨0, D.hM k⟩).1 k| :=
                abs_sub_le _ _ _
            _ = |(folk_carrotVec S D δ hδ0 hδ1 k nextR).1 k - folk_carrotAvg S D k k| +
                  |(folk_carrotVec S D δ hδ0 hδ1 k ⟨0, D.hM k⟩).1 k - folk_carrotAvg S D k k| := by
                rw [abs_sub_comm (folk_carrotAvg S D k k)]
            _ ≤ Ec * (1 - δ) + Ec * (1 - δ) := add_le_add h1 h2
            _ = 2 * Ec * (1 - δ) := by ring
        have hnext_ir :
            (3 / 4 : ℝ) * (folk_carrotAvg S D k k - S.stageReturn k (D.punish k)) ≤
              (folk_carrotVec S D δ hδ0 hδ1 k nextR).1 k - S.stageReturn k (D.punish k) := by
          have hc := (abs_le.mp (folk_carrotCoord_sub_avg_le S D hδ0 hδ1 k nextR k)).1
          have hir := hgap_ir k
          dsimp [folk_carrotVec]
          linarith
        have hgeom_ge : (L : ℝ) * (3 / 4 : ℝ) ≤ folk_geomSum L δ := by
          calc (L : ℝ) * (3 / 4 : ℝ)
              = ∑ _t : Fin L, (3 / 4 : ℝ) := by simp
            _ ≤ ∑ t : Fin L, δ ^ t.1 :=
                Finset.sum_le_sum fun t _ =>
                  hδL34.trans (pow_le_pow_of_le_one hδ0.le hδ1.le (Nat.le_of_lt t.2))
            _ = folk_geomSum L δ := rfl
        have h1δL : 1 - δ ^ L = (1 - δ) * folk_geomSum L δ := by
          rw [← folk_geomSum_mul_neg L δ, mul_comm]
        have hdecomp :
            δ * ((folk_carrotVec S D δ hδ0 hδ1 k nextR).1 k -
                (folk_stickStep S D δ hδ0 hδ1 k L).1 k) =
              δ * (1 - δ ^ L) *
                  ((folk_carrotVec S D δ hδ0 hδ1 k nextR).1 k - S.stageReturn k (D.punish k)) +
                δ * δ ^ L *
                  ((folk_carrotVec S D δ hδ0 hδ1 k nextR).1 k -
                    (folk_carrotVec S D δ hδ0 hδ1 k ⟨0, D.hM k⟩).1 k) := by
          rw [hcoord]
          ring
        have hgap_nonneg : 0 ≤ folk_carrotAvg S D k k - S.stageReturn k (D.punish k) :=
          (sub_pos.mpr (D.hCarrotIR k)).le
        have hG1 : 1 ≤ folk_geomSum L δ := (folk_geomSum_bounds hLpos hδ0 hδ1).1
        have hm1 : (3 / 4 : ℝ) * ((L : ℝ) * (3 / 4 : ℝ)) ≤ δ * folk_geomSum L δ :=
          mul_le_mul hδ34 hgeom_ge (mul_nonneg (Nat.cast_nonneg L) (by norm_num)) hδ0.le
        have hm2 : (27 / 64 : ℝ) *
              ((L : ℝ) * (folk_carrotAvg S D k k - S.stageReturn k (D.punish k))) ≤
            (δ * folk_geomSum L δ) *
              ((folk_carrotVec S D δ hδ0 hδ1 k nextR).1 k - S.stageReturn k (D.punish k)) := by
          calc (27 / 64 : ℝ) * ((L : ℝ) * (folk_carrotAvg S D k k - S.stageReturn k (D.punish k)))
              = ((3 / 4 : ℝ) * ((L : ℝ) * (3 / 4 : ℝ))) *
                  ((3 / 4 : ℝ) * (folk_carrotAvg S D k k - S.stageReturn k (D.punish k))) := by
                ring
            _ ≤ (δ * folk_geomSum L δ) *
                  ((folk_carrotVec S D δ hδ0 hδ1 k nextR).1 k - S.stageReturn k (D.punish k)) :=
                mul_le_mul hm1 hnext_ir (mul_nonneg (by norm_num) hgap_nonneg)
                  (mul_nonneg hδ0.le (by linarith))
        have hterm1 :
            (1 - δ) * ((27 / 64 : ℝ) *
                ((L : ℝ) * (folk_carrotAvg S D k k - S.stageReturn k (D.punish k)))) ≤
              δ * (1 - δ ^ L) *
                ((folk_carrotVec S D δ hδ0 hδ1 k nextR).1 k - S.stageReturn k (D.punish k)) := by
          rw [h1δL]
          have hmul := mul_le_mul_of_nonneg_left hm2 h1δ_pos.le
          exact hmul.trans_eq (by ring)
        have hterm2 :
            -(1 - δ) * (2 * Ec) ≤
              δ * δ ^ L *
                ((folk_carrotVec S D δ hδ0 hδ1 k nextR).1 k -
                  (folk_carrotVec S D δ hδ0 hδ1 k ⟨0, D.hM k⟩).1 k) := by
          have hp1 : -(2 * Ec * (1 - δ)) ≤
              (folk_carrotVec S D δ hδ0 hδ1 k nextR).1 k -
                (folk_carrotVec S D δ hδ0 hδ1 k ⟨0, D.hM k⟩).1 k :=
            (abs_le.mp hphase).1
          have hδp : δ * δ ^ L ≤ 1 := by
            have : δ ^ L ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
            nlinarith [hδ0, hδ1]
          have hδp0 : 0 ≤ δ * δ ^ L := mul_nonneg hδ0.le (pow_nonneg hδ0.le L)
          have h1 : (δ * δ ^ L) * (-(2 * Ec * (1 - δ))) ≤
              (δ * δ ^ L) * ((folk_carrotVec S D δ hδ0 hδ1 k nextR).1 k -
                (folk_carrotVec S D δ hδ0 hδ1 k ⟨0, D.hM k⟩).1 k) :=
            mul_le_mul_of_nonneg_left hp1 hδp0
          have h2 : -(1 - δ) * (2 * Ec) ≤ (δ * δ ^ L) * (-(2 * Ec * (1 - δ))) := by
            have h3 : (δ * δ ^ L) * (2 * Ec * (1 - δ)) ≤ 1 * (2 * Ec * (1 - δ)) :=
              mul_le_mul_of_nonneg_right hδp (mul_nonneg (by positivity) h1δ_pos.le)
            linarith
          exact h2.trans h1
        have hL_eff := mul_le_mul_of_nonneg_left (hLbound k)
          (mul_nonneg h1δ_pos.le (by norm_num : (0 : ℝ) ≤ 27 / 64))
        have hEcEq : 4 * (D.M k : ℝ) ^ 2 * S.bound = 2 * Ec := by dsimp [Ec]; ring
        rw [hEcEq] at hL_eff
        have hL_exp : (1 - δ) * (2 * S.bound) + (1 - δ) * (2 * Ec) ≤
            (1 - δ) * ((27 / 64 : ℝ) *
              ((L : ℝ) * (folk_carrotAvg S D k k - S.stageReturn k (D.punish k)))) := by
          have h1 : (1 - δ) * (2 * S.bound) + (1 - δ) * (2 * Ec) ≤
              ((1 - δ) * (27 / 64 : ℝ)) * (4 * (2 * S.bound + 2 * Ec + 1)) := by
            have hcomb0 : (1 - δ) * (2 * S.bound) + (1 - δ) * (2 * Ec) =
                (1 - δ) * (2 * S.bound + 2 * Ec) := by ring
            have hcomb1 : ((1 - δ) * (27 / 64 : ℝ)) * (4 * (2 * S.bound + 2 * Ec + 1)) =
                (1 - δ) * ((27 / 16 : ℝ) * (2 * S.bound + 2 * Ec + 1)) := by ring
            rw [hcomb0, hcomb1]
            refine mul_le_mul_of_nonneg_left ?_ h1δ_pos.le
            linarith
          exact h1.trans (hL_eff.trans_eq (by ring))
        have hcomb : (1 - δ) * (2 * S.bound) ≤
            δ * ((folk_carrotVec S D δ hδ0 hδ1 k nextR).1 k -
              (folk_stickStep S D δ hδ0 hδ1 k L).1 k) := by
          rw [hdecomp]
          linarith
        have hstage : (1 - δ) * (S.stageReturn k (Function.update (D.carrot k r) k a') -
            S.stageReturn k (D.carrot k r)) ≤ (1 - δ) * (2 * S.bound) :=
          mul_le_mul_of_nonneg_left hstDiff h1δ_pos.le
        linarith
      · have h1 := (abs_le.mp (folk_carrotCoord_sub_avg_le S D hδ0 hδ1 i nextR k)).1
        have h2 := (abs_le.mp (folk_stickStep_sub_avg_le S D hδ0 hδ1 k (le_refl L) k)).2
        have hpair := hgap_pair i k (Ne.symm hki)
        have hEci : 0 ≤ 2 * (D.M i : ℝ) ^ 2 * S.bound := by positivity
        have hEck : 0 ≤ 2 * (D.M k : ℝ) ^ 2 * S.bound := by positivity
        have hL0 : 0 ≤ 2 * (L : ℝ) * S.bound := by positivity
        have h4B : 4 * S.bound * (1 - δ) ≤ (folk_carrotAvg S D i k - folk_carrotAvg S D k k) / 2 := by
          have hC : 4 * S.bound ≤ 2 * (L : ℝ) * S.bound + 2 * (D.M i : ℝ) ^ 2 * S.bound +
              (2 * (L : ℝ) * S.bound + 2 * (D.M k : ℝ) ^ 2 * S.bound) + 4 * S.bound + 1 := by
            linarith
          exact (mul_le_mul_of_nonneg_right hC h1δ_pos.le).trans hpair
        have hdiff : (folk_carrotAvg S D i k - folk_carrotAvg S D k k) / 2 ≤
            (folk_carrotVec S D δ hδ0 hδ1 i nextR).1 k -
              (folk_stickStep S D δ hδ0 hδ1 k L).1 k := by
          have hC : (2 * (D.M i : ℝ) ^ 2 * S.bound +
              (2 * (L : ℝ) * S.bound + 2 * (D.M k : ℝ) ^ 2 * S.bound)) * (1 - δ) ≤
              (folk_carrotAvg S D i k - folk_carrotAvg S D k k) / 2 := by
            have hC0 : 2 * (D.M i : ℝ) ^ 2 * S.bound +
                (2 * (L : ℝ) * S.bound + 2 * (D.M k : ℝ) ^ 2 * S.bound) ≤
                2 * (L : ℝ) * S.bound + 2 * (D.M i : ℝ) ^ 2 * S.bound +
                  (2 * (L : ℝ) * S.bound + 2 * (D.M k : ℝ) ^ 2 * S.bound) + 4 * S.bound + 1 := by
              linarith
            exact (mul_le_mul_of_nonneg_right hC0 h1δ_pos.le).trans hpair
          have hsum_err : 2 * (D.M i : ℝ) ^ 2 * S.bound * (1 - δ) +
              (2 * (L : ℝ) * S.bound + 2 * (D.M k : ℝ) ^ 2 * S.bound) * (1 - δ) ≤
              (folk_carrotAvg S D i k - folk_carrotAvg S D k k) / 2 := by
            linarith
          dsimp [folk_carrotVec]
          linarith
        have hstage : (1 - δ) * (S.stageReturn k (Function.update (D.carrot i r) k a') -
            S.stageReturn k (D.carrot i r)) ≤ (1 - δ) * (2 * S.bound) :=
          mul_le_mul_of_nonneg_left hstDiff h1δ_pos.le
        have h2B : (1 - δ) * (2 * S.bound) ≤
            δ * ((folk_carrotAvg S D i k - folk_carrotAvg S D k k) / 2) := by
          have hgap0 : 0 ≤ (folk_carrotAvg S D i k - folk_carrotAvg S D k k) / 2 := by
            have : 0 ≤ 4 * S.bound * (1 - δ) := by positivity
            linarith
          have hhalf : (1 - δ) * (2 * S.bound) ≤
              (3 / 4 : ℝ) * ((folk_carrotAvg S D i k - folk_carrotAvg S D k k) / 2) := by
            linarith
          exact hhalf.trans (mul_le_mul_of_nonneg_right hδ34 hgap0)
        have h3 : δ * ((folk_carrotAvg S D i k - folk_carrotAvg S D k k) / 2) ≤
            δ * ((folk_carrotVec S D δ hδ0 hδ1 i nextR).1 k -
              (folk_stickStep S D δ hδ0 hδ1 k L).1 k) :=
          mul_le_mul_of_nonneg_left hdiff hδ0.le
        linarith
  exact ⟨D.carrot i r, w, hw_mem, hbell, hU,
    (coalitionStrongIC_one_iff_unilateralIC G (D.carrot i r) w).mpr hU⟩

/-- Helper: APS decomposition for stick state `folk_stickStep S D δ i (s.1 + 1)`. -/
theorem folk_stick_in_apsOp {n : ℕ} {A : Fin n → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (S : folk_StageGame n A) (D : folk_FullDimSpec S)
    {L : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδ34 : (3 / 4 : ℝ) ≤ δ)
    (hgap_pair : ∀ i j : Fin n, i ≠ j →
      (2 * (L : ℝ) * S.bound + 2 * (D.M i : ℝ) ^ 2 * S.bound +
          (2 * (L : ℝ) * S.bound + 2 * (D.M j : ℝ) ^ 2 * S.bound) + 4 * S.bound + 1) * (1 - δ) ≤
        (folk_carrotAvg S D i j - folk_carrotAvg S D j j) / 2)
    (i : Fin n) (s : Fin L) :
    folk_stickStep S D δ hδ0 hδ1 i (s.1 + 1) ∈
      apsOp (folk_perfectGame S δ hδ0 hδ1) 1 (folk_stickCarrotSet S D L δ hδ0 hδ1) := by
  let G := folk_perfectGame S δ hδ0 hδ1
  let W := folk_stickCarrotSet S D L δ hδ0 hδ1
  let w : (∀ j, A j) → BoxVec n G.bound := fun y =>
    Option.elim (folk_firstDiff (D.punish i) y) (folk_stickStep S D δ hδ0 hδ1 i s.1)
      (fun k => if k = i then folk_stickStep S D δ hδ0 hδ1 i s.1
        else folk_stickStep S D δ hδ0 hδ1 k L)
  have hw_mem : ∀ y, w y ∈ W := by
    intro y
    dsimp [w]
    cases folk_firstDiff (D.punish i) y with
    | none => exact folk_stickStep_mem_stickCarrotSet S D δ hδ0 hδ1 i (Nat.le_of_lt s.2)
    | some k =>
      dsimp only [Option.elim]
      split_ifs
      · exact folk_stickStep_mem_stickCarrotSet S D δ hδ0 hδ1 i (Nat.le_of_lt s.2)
      · exact folk_stickStep_mem_stickCarrotSet S D δ hδ0 hδ1 k (le_refl L)
  have hw0 : w (D.punish i) = folk_stickStep S D δ hδ0 hδ1 i s.1 := by
    simp [w, folk_firstDiff_self]
  have hbell : ∀ j, (folk_stickStep S D δ hδ0 hδ1 i (s.1 + 1)).1 j =
      evalReturn G (D.punish i) w j := by
    intro j
    change evalReturn G (D.punish i) (fun _ => folk_stickStep S D δ hδ0 hδ1 i s.1) j =
      evalReturn G (D.punish i) w j
    rw [folk_evalReturn_perfect, folk_evalReturn_perfect, hw0]
  have hU : UnilateralIC G (D.punish i) w := by
    intro k a'
    rw [folk_evalReturn_perfect, folk_evalReturn_perfect, hw0]
    have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
    by_cases ha : a' = D.punish i k
    · subst ha
      simp [Function.update_eq_self, hw0]
    · by_cases hki : k = i
      · subst hki
        have hwdev : w (Function.update (D.punish k) k a') =
            folk_stickStep S D δ hδ0 hδ1 k s.1 := by
          simp [w, folk_firstDiff_update ha]
        rw [hwdev]
        exact add_le_add (mul_le_mul_of_nonneg_left (D.hPunishBR k a') h1δ_pos.le) le_rfl
      · have hwdev : w (Function.update (D.punish i) k a') =
            folk_stickStep S D δ hδ0 hδ1 k L := by
          simp [w, folk_firstDiff_update ha, hki]
        rw [hwdev]
        have hB : 0 ≤ S.bound := S.hbound
        have hstDiff : S.stageReturn k (Function.update (D.punish i) k a') -
            S.stageReturn k (D.punish i) ≤ 2 * S.bound := by
          have h1 := (abs_le.mp (S.hstageBound k (Function.update (D.punish i) k a'))).2
          have h2 := (abs_le.mp (S.hstageBound k (D.punish i))).1
          linarith
        have h1 := (abs_le.mp (folk_stickStep_sub_avg_le S D hδ0 hδ1 i (Nat.le_of_lt s.2) k)).1
        have h2 := (abs_le.mp (folk_stickStep_sub_avg_le S D hδ0 hδ1 k (le_refl L) k)).2
        have hpair := hgap_pair i k (Ne.symm hki)
        have hEci : 0 ≤ 2 * (D.M i : ℝ) ^ 2 * S.bound := by positivity
        have hEck : 0 ≤ 2 * (D.M k : ℝ) ^ 2 * S.bound := by positivity
        have hL0 : 0 ≤ 2 * (L : ℝ) * S.bound := by positivity
        have h4B : 4 * S.bound * (1 - δ) ≤ (folk_carrotAvg S D i k - folk_carrotAvg S D k k) / 2 := by
          have hC : 4 * S.bound ≤ 2 * (L : ℝ) * S.bound + 2 * (D.M i : ℝ) ^ 2 * S.bound +
              (2 * (L : ℝ) * S.bound + 2 * (D.M k : ℝ) ^ 2 * S.bound) + 4 * S.bound + 1 := by
            linarith
          exact (mul_le_mul_of_nonneg_right hC h1δ_pos.le).trans hpair
        have hdiff : (folk_carrotAvg S D i k - folk_carrotAvg S D k k) / 2 ≤
            (folk_stickStep S D δ hδ0 hδ1 i s.1).1 k - (folk_stickStep S D δ hδ0 hδ1 k L).1 k := by
          have hC : ((2 * (L : ℝ) * S.bound + 2 * (D.M i : ℝ) ^ 2 * S.bound) +
              (2 * (L : ℝ) * S.bound + 2 * (D.M k : ℝ) ^ 2 * S.bound)) * (1 - δ) ≤
              (folk_carrotAvg S D i k - folk_carrotAvg S D k k) / 2 := by
            have hC0 : (2 * (L : ℝ) * S.bound + 2 * (D.M i : ℝ) ^ 2 * S.bound) +
                (2 * (L : ℝ) * S.bound + 2 * (D.M k : ℝ) ^ 2 * S.bound) ≤
                2 * (L : ℝ) * S.bound + 2 * (D.M i : ℝ) ^ 2 * S.bound +
                  (2 * (L : ℝ) * S.bound + 2 * (D.M k : ℝ) ^ 2 * S.bound) + 4 * S.bound + 1 := by
              linarith
            exact (mul_le_mul_of_nonneg_right hC0 h1δ_pos.le).trans hpair
          have hsum_err : (2 * (L : ℝ) * S.bound + 2 * (D.M i : ℝ) ^ 2 * S.bound) * (1 - δ) +
              (2 * (L : ℝ) * S.bound + 2 * (D.M k : ℝ) ^ 2 * S.bound) * (1 - δ) ≤
              (folk_carrotAvg S D i k - folk_carrotAvg S D k k) / 2 := by
            linarith
          linarith
        have hstage : (1 - δ) * (S.stageReturn k (Function.update (D.punish i) k a') -
            S.stageReturn k (D.punish i)) ≤ (1 - δ) * (2 * S.bound) :=
          mul_le_mul_of_nonneg_left hstDiff h1δ_pos.le
        have h2B : (1 - δ) * (2 * S.bound) ≤
            δ * ((folk_carrotAvg S D i k - folk_carrotAvg S D k k) / 2) := by
          have hgap0 : 0 ≤ (folk_carrotAvg S D i k - folk_carrotAvg S D k k) / 2 := by
            have : 0 ≤ 4 * S.bound * (1 - δ) := by positivity
            linarith
          have hhalf : (1 - δ) * (2 * S.bound) ≤
              (3 / 4 : ℝ) * ((folk_carrotAvg S D i k - folk_carrotAvg S D k k) / 2) := by
            linarith
          exact hhalf.trans (mul_le_mul_of_nonneg_right hδ34 hgap0)
        have h3 : δ * ((folk_carrotAvg S D i k - folk_carrotAvg S D k k) / 2) ≤
            δ * ((folk_stickStep S D δ hδ0 hδ1 i s.1).1 k -
              (folk_stickStep S D δ hδ0 hδ1 k L).1 k) :=
          mul_le_mul_of_nonneg_left hdiff hδ0.le
        linarith
  exact ⟨D.punish i, w, hw_mem, hbell, hU,
    (coalitionStrongIC_one_iff_unilateralIC G (D.punish i) w).mpr hU⟩

/-- Bundled witness that the finite stick-and-carrot set `W` contains `v*`, all carrot states,
    is finite, and is APS self-generating (`W ⊆ apsOp G 1 W`). -/
structure folk_SelfGenWitness {n : ℕ} {A : Fin n → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (S : folk_StageGame n A) (D : folk_FullDimSpec S)
    (L : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) : Prop where
  finite : (folk_stickCarrotSet S D L δ hδ0 hδ1).Finite
  vStar_mem : folk_vStarVec S D ∈ folk_stickCarrotSet S D L δ hδ0 hδ1
  carrot_mem : ∀ i,
    folk_carrotVec S D δ hδ0 hδ1 i ⟨0, D.hM i⟩ ∈ folk_stickCarrotSet S D L δ hδ0 hδ1
  self_generating :
    folk_stickCarrotSet S D L δ hδ0 hδ1 ⊆
      apsOp (folk_perfectGame S δ hδ0 hδ1) 1 (folk_stickCarrotSet S D L δ hδ0 hδ1)

/-- **Fudenberg–Maskin (1986) Full-Dimensionality Self-Generation Theorem:**
    Under strict individual rationality and full-dimensionality carrot separation, there exist a
    stick length `L > 0` and a discount threshold `δ₀ ∈ (0, 1)` such that for every `δ ∈ (δ₀, 1)`,
    the finite stick-and-carrot set `W` satisfies `W ⊆ apsOp (folk_perfectGame S δ) 1 W`. -/
theorem folk_fudenberg_maskin_self_generating {n : ℕ} {A : Fin n → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (S : folk_StageGame n A) (D : folk_FullDimSpec S) :
    ∃ L : ℕ, 0 < L ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧
      ∀ (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1), δ₀ < δ →
        folk_SelfGenWitness S D L δ hδ0 hδ1 := by
  have hL_each : ∀ i : Fin n, ∃ L_i : ℕ,
      4 * (2 * S.bound + 4 * (D.M i : ℝ) ^ 2 * S.bound + 1) ≤
        (L_i : ℝ) * (folk_carrotAvg S D i i - S.stageReturn i (D.punish i)) := by
    intro i
    have hgap : 0 < folk_carrotAvg S D i i - S.stageReturn i (D.punish i) :=
      sub_pos.mpr (D.hCarrotIR i)
    obtain ⟨L_i, hLi⟩ := exists_nat_gt
      ((4 * (2 * S.bound + 4 * (D.M i : ℝ) ^ 2 * S.bound + 1)) /
        (folk_carrotAvg S D i i - S.stageReturn i (D.punish i)))
    exact ⟨L_i, (div_lt_iff₀ hgap).mp hLi |>.le⟩
  choose L_of hL_of using hL_each
  let L : ℕ := 1 + Finset.univ.sup L_of
  have hLpos : 0 < L := by dsimp [L]; omega
  have hLbound : ∀ i : Fin n,
      4 * (2 * S.bound + 4 * (D.M i : ℝ) ^ 2 * S.bound + 1) ≤
        (L : ℝ) * (folk_carrotAvg S D i i - S.stageReturn i (D.punish i)) := by
    intro i
    have hle : (L_of i : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_add_left _ 1)
    have hgap : 0 ≤ folk_carrotAvg S D i i - S.stageReturn i (D.punish i) :=
      (sub_pos.mpr (D.hCarrotIR i)).le
    exact (hL_of i).trans (mul_le_mul_of_nonneg_right hle hgap)
  have hK_vStar : ∀ i : Fin n, ∃ K_i : ℕ,
      (2 * (2 * (L : ℝ) * S.bound + 2 * (D.M i : ℝ) ^ 2 * S.bound + 4 * S.bound + 1)) /
        (S.stageReturn i D.aStar - folk_carrotAvg S D i i) < K_i :=
    fun _ => exists_nat_gt _
  have hK_ir : ∀ i : Fin n, ∃ K_i : ℕ,
      (4 * (2 * (D.M i : ℝ) ^ 2 * S.bound + 1)) /
        (folk_carrotAvg S D i i - S.stageReturn i (D.punish i)) < K_i :=
    fun _ => exists_nat_gt _
  have hK_pair : ∀ p : Fin n × Fin n, ∃ K_p : ℕ,
      if p.1 ≠ p.2 then
        (2 * (2 * (L : ℝ) * S.bound + 2 * (D.M p.1 : ℝ) ^ 2 * S.bound +
            (2 * (L : ℝ) * S.bound + 2 * (D.M p.2 : ℝ) ^ 2 * S.bound) + 4 * S.bound + 1)) /
          (folk_carrotAvg S D p.1 p.2 - folk_carrotAvg S D p.2 p.2) < K_p
      else 0 < K_p := by
    intro ⟨i, j⟩
    by_cases hij : i ≠ j
    · obtain ⟨K_p, hKp⟩ := exists_nat_gt
        ((2 * (2 * (L : ℝ) * S.bound + 2 * (D.M i : ℝ) ^ 2 * S.bound +
            (2 * (L : ℝ) * S.bound + 2 * (D.M j : ℝ) ^ 2 * S.bound) + 4 * S.bound + 1)) /
          (folk_carrotAvg S D i j - folk_carrotAvg S D j j))
      exact ⟨K_p, by simp [hij, hKp]⟩
    · exact ⟨1, by simp [hij]⟩
  choose Kv hKv using hK_vStar
  choose Kir hKir using hK_ir
  choose Kp hKp using hK_pair
  let K : ℕ := 4 * L + 4 + Finset.univ.sup Kv + Finset.univ.sup Kir + Finset.univ.sup Kp
  have hK4 : (4 : ℝ) ≤ K := by
    have : 4 ≤ K := by omega
    exact_mod_cast this
  have hKL : 4 * (L : ℝ) ≤ (K : ℝ) := by
    have : 4 * L ≤ K := by omega
    exact_mod_cast this
  have hKpos : (0 : ℝ) < K := by linarith
  let δ₀ : ℝ := 1 - 1 / (K : ℝ)
  have hδ₀0 : 0 < δ₀ := by
    have hinv : 1 / (K : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hK4
    linarith
  have hδ₀1 : δ₀ < 1 := by
    have : 0 < 1 / (K : ℝ) := one_div_pos.mpr hKpos
    linarith
  refine ⟨L, hLpos, δ₀, hδ₀0, hδ₀1, fun δ hδ0 hδ1 hδgt => ?_⟩
  have h1δ_lt : 1 - δ < 1 / (K : ℝ) := by
    dsimp [δ₀] at hδgt
    linarith
  have h1δ_K : (K : ℝ) * (1 - δ) < 1 := by
    calc (K : ℝ) * (1 - δ) < (K : ℝ) * (1 / (K : ℝ)) := mul_lt_mul_of_pos_left h1δ_lt hKpos
      _ = 1 := mul_one_div_cancel hKpos.ne'
  have hδ34 : (3 / 4 : ℝ) ≤ δ := by
    have hinv : 1 / (K : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hK4
    linarith
  have hδL34 : (3 / 4 : ℝ) ≤ δ ^ L := by
    have hL1δ : (L : ℝ) * (1 - δ) ≤ 1 / 4 := by
      have hmul : (L : ℝ) * (1 - δ) ≤ (L : ℝ) * (1 / (K : ℝ)) :=
        mul_le_mul_of_nonneg_left h1δ_lt.le (Nat.cast_nonneg _)
      have hLK : (L : ℝ) * (1 / (K : ℝ)) ≤ 1 / 4 := by
        rw [mul_one_div, div_le_iff₀ hKpos]
        linarith
      exact hmul.trans hLK
    have hbern := folk_bernoulli_pow_ge hδ0.le hδ1.le L
    linarith
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hB : 0 ≤ S.bound := S.hbound
  have hgap_vStar : ∀ k : Fin n,
      (2 * (L : ℝ) * S.bound + 2 * (D.M k : ℝ) ^ 2 * S.bound + 4 * S.bound + 1) * (1 - δ) ≤
        (S.stageReturn k D.aStar - folk_carrotAvg S D k k) / 2 := by
    intro k
    have hgap : 0 < S.stageReturn k D.aStar - folk_carrotAvg S D k k :=
      sub_pos.mpr (D.hCarrotBelow k)
    have hKvle : (Kv k : ℝ) ≤ (K : ℝ) := by
      have : Kv k ≤ K := (Finset.le_sup (Finset.mem_univ k)).trans (by omega)
      exact_mod_cast this
    have hmul : 2 * (2 * (L : ℝ) * S.bound + 2 * (D.M k : ℝ) ^ 2 * S.bound + 4 * S.bound + 1) <
        (K : ℝ) * (S.stageReturn k D.aStar - folk_carrotAvg S D k k) :=
      (div_lt_iff₀ hgap).mp ((hKv k).trans_le hKvle)
    have h1 := mul_lt_mul_of_pos_right hmul h1δ_pos
    have h2 := mul_lt_mul_of_pos_right h1δ_K hgap
    linarith
  have hgap_ir : ∀ k : Fin n,
      2 * (D.M k : ℝ) ^ 2 * S.bound * (1 - δ) ≤
        (folk_carrotAvg S D k k - S.stageReturn k (D.punish k)) / 4 := by
    intro k
    have hgap : 0 < folk_carrotAvg S D k k - S.stageReturn k (D.punish k) :=
      sub_pos.mpr (D.hCarrotIR k)
    have hKirle : (Kir k : ℝ) ≤ (K : ℝ) := by
      have : Kir k ≤ K := (Finset.le_sup (Finset.mem_univ k)).trans (by omega)
      exact_mod_cast this
    have hmul : 4 * (2 * (D.M k : ℝ) ^ 2 * S.bound + 1) <
        (K : ℝ) * (folk_carrotAvg S D k k - S.stageReturn k (D.punish k)) :=
      (div_lt_iff₀ hgap).mp ((hKir k).trans_le hKirle)
    have h1 := mul_lt_mul_of_pos_right hmul h1δ_pos
    have h2 := mul_lt_mul_of_pos_right h1δ_K hgap
    linarith
  have hgap_pair : ∀ i j : Fin n, i ≠ j →
      (2 * (L : ℝ) * S.bound + 2 * (D.M i : ℝ) ^ 2 * S.bound +
          (2 * (L : ℝ) * S.bound + 2 * (D.M j : ℝ) ^ 2 * S.bound) + 4 * S.bound + 1) * (1 - δ) ≤
        (folk_carrotAvg S D i j - folk_carrotAvg S D j j) / 2 := by
    intro i j hij
    have hgap : 0 < folk_carrotAvg S D i j - folk_carrotAvg S D j j :=
      sub_pos.mpr (D.hFullDim i j hij)
    have hKple : (Kp (i, j) : ℝ) ≤ (K : ℝ) := by
      have : Kp (i, j) ≤ K := (Finset.le_sup (Finset.mem_univ (i, j))).trans (by omega)
      exact_mod_cast this
    have hKp_raw := hKp (i, j)
    dsimp only at hKp_raw
    rw [if_pos hij] at hKp_raw
    have hmul :
        2 * (2 * (L : ℝ) * S.bound + 2 * (D.M i : ℝ) ^ 2 * S.bound +
            (2 * (L : ℝ) * S.bound + 2 * (D.M j : ℝ) ^ 2 * S.bound) + 4 * S.bound + 1) <
          (K : ℝ) * (folk_carrotAvg S D i j - folk_carrotAvg S D j j) :=
      (div_lt_iff₀ hgap).mp (hKp_raw.trans_le hKple)
    have h1 := mul_lt_mul_of_pos_right hmul h1δ_pos
    have h2 := mul_lt_mul_of_pos_right h1δ_K hgap
    linarith
  refine ⟨folk_stickCarrotSet_finite S D L δ hδ0 hδ1,
    folk_vStar_mem_stickCarrotSet S D L δ hδ0 hδ1,
    fun i => folk_carrot_mem_stickCarrotSet S D L δ hδ0 hδ1 i ⟨0, D.hM i⟩, ?_⟩
  intro v hv
  rcases hv with (rfl | ⟨i, r, rfl⟩) | ⟨i, s, rfl⟩
  · exact folk_vStar_in_apsOp S D hδ0 hδ1 hδ34 hgap_vStar
  · exact folk_carrot_in_apsOp S D hLpos hδ0 hδ1 hδ34 hδL34 hLbound hgap_ir hgap_pair i r
  · exact folk_stick_in_apsOp S D hδ0 hδ1 hδ34 hgap_pair i s

/-- **Fudenberg–Maskin Public Perfect Equilibrium Extraction:**
    For every `δ ∈ (δ₀, 1)` from `folk_fudenberg_maskin_self_generating`,
    `aps_self_generation_extracts_ppe` extracts a repeated-game Public Perfect Equilibrium `(σ, V)`
    of `folk_perfectGame S δ` with initial value `V [] = folk_vStarVec S D` and all continuation
    values in `folk_stickCarrotSet`. -/
theorem folk_fudenberg_maskin_ppe {n : ℕ} {A : Fin n → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (S : folk_StageGame n A) (D : folk_FullDimSpec S) :
    ∃ L : ℕ, 0 < L ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧
      ∀ (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1), δ₀ < δ →
        ∃ (σ : PublicStrategy (folk_perfectGame S δ hδ0 hδ1))
          (V : List (∀ i, A i) → BoxVec n (folk_perfectGame S δ hδ0 hδ1).bound),
          V [] = folk_vStarVec S D ∧
          (∀ h, V h ∈ folk_stickCarrotSet S D L δ hδ0 hδ1) ∧
          IsPublicPerfectEq (folk_perfectGame S δ hδ0 hδ1) σ V := by
  obtain ⟨L, hL, δ₀, hδ00, hδ01, hSG⟩ := folk_fudenberg_maskin_self_generating S D
  refine ⟨L, hL, δ₀, hδ00, hδ01, fun δ hδ0 hδ1 hδgt => ?_⟩
  have hcert := hSG δ hδ0 hδ1 hδgt
  exact aps_self_generation_extracts_ppe (folk_perfectGame S δ hδ0 hδ1)
    hcert.self_generating hcert.vStar_mem

/-! ## Part 4: Low-Discount Impossibility Wall (2-Player Prisoner's Dilemma) -/

/-- **Low-Discount Impossibility Wall (2-Player Prisoner's Dilemma):**
    In the 2-player Prisoner's Dilemma with perfect monitoring (`P.γ = 0`) and low discount factor
    `P.δ < P.g / (1 + P.g)`, no Public Perfect Equilibrium `(σ, V)` achieves full cooperation
    `(1, 1)` (`gc2CoopVec P`), and every PPE has total initial value `< 2`. -/
theorem folk_low_discount_impossible_wall (P : GuardedCommons2Spec)
    (hγ : P.γ = 0) (hδ : P.δ < P.g / (1 + P.g)) :
    (∀ (σ : PublicStrategy (gc2Game P)) (V : List Bool → BoxVec 2 (gc2Game P).bound),
      IsPublicPerfectEq (gc2Game P) σ V → (V []).1 0 + (V []).1 1 < 2) ∧
    ¬ ∃ (σ : PublicStrategy (gc2Game P)) (V : List Bool → BoxVec 2 (gc2Game P).bound),
      IsPublicPerfectEq (gc2Game P) σ V ∧ V [] = gc2CoopVec P := by
  have hcrit : P.δ < gc2DeltaCrit P.g P.γ := by
    rw [hγ, gc2_deltaCrit_zero_noise]
    exact hδ
  have hbelow : P.δ * (1 - P.γ) < (1 - P.δ) * P.g := by
    have hnot : ¬ (1 - P.δ) * P.g ≤ P.δ * (1 - P.γ) := by
      rw [gc2_threshold_iff_deltaCrit]
      exact not_le_of_gt hcrit
    exact lt_of_not_ge hnot
  obtain ⟨hall, hnoCoop⟩ := coop_impossible_below_threshold P hbelow
  refine ⟨fun σ V hPPE => ?_, fun ⟨σ, V, hPPE, hV0⟩ => ?_⟩
  · have hmem : V [] ∈ SelfGenSet (gc2Game P) 1 :=
      (mem_selfGenSet_iff_ppe (gc2Game P) (V [])).mpr ⟨σ, V, rfl, hPPE⟩
    exact hall (V []) hmem
  · have hmem : gc2CoopVec P ∈ SelfGenSet (gc2Game P) 1 :=
      (mem_selfGenSet_iff_ppe (gc2Game P) (gc2CoopVec P)).mpr ⟨σ, V, hV0, hPPE⟩
    exact hnoCoop hmem

end ConstructiveSynthesis.Folk
