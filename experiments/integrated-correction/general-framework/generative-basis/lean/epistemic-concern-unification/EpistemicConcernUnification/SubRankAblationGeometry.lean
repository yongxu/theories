import RealDynamics.FrobeniusResidual
import Mathlib.Tactic

/-!
# Sub-Rank Ablation Geometry, Inhibitory Backfire, and Collinear Impossibility (`EpistemicConcernUnification.SubRankAblationGeometry`)

Layer-2 Mathlib module (`Std 3`: `propext`, `Classical.choice`, `Quot.sound` only; zero
`UniversalKernel` / `QuantumOperatorLayer` imports; zero `sorry`, zero `axiom`, zero `unsafe`,
zero `lemma` / `private` / `class` / `instance`, zero `MARKET_WORDS`, zero `firewall` names).

Reuses Euclidean inner-product and norm primitives (`eucDot`, `eucSqNorm`, `eucNorm`,
`abs_eucDot_le_mul_eucNorm`, `eucNorm_add_le`, `eucNorm_sub_le`) from
`RealDynamics.FrobeniusResidual`.

## Main Results
1. **Orthogonal Projection Ablation & Pythagorean Decomposition (`projectOutOne`, `ablateSubspace`):**
   Proves exact orthogonality residuals (`eucDot_projectOutOne_self`, `ablateSubspace_orth_mem`),
   non-expansion (`eucSqNorm_ablateSubspace_le`, `eucNorm_ablateSubspace_le`), and Pythagorean
   energy decomposition (`projectOutOne_pythagorean`, `ablateSubspace_pythagorean`) along any
   orthonormal direction list `vs : List (Fin d → ℝ)`.
2. **Sub-Rank Inhibitory Cancellation Backfire (`subrank_projection_ablation_strictly_worsens_gap`):**
   Proves the general structural criterion on `Fin d → ℝ` where ablating one direction `v₁`
   removes an inhibitory/canceling component and strictly increases `|eucDot g (projectOutOne v₁ x)|`,
   together with an explicit inhabited `Fin 3 → ℝ` witness (`subrank_backfire_fin3_witness`,
   modeling `0.277 -> 0.342 -> 0` under rank-1 vs. rank-2 ablation).
3. **Admissible Rank Window & Collinear Impossibility Wall
   (`effective_ablation_rank_window_and_collinear_wall`, `collinear_subspace_impossibility`):**
   Formalizes adversarial readout `advScore`, benign capability readout `benignReadout`, and
   `T1` preservation `t1_preserved`; proves the general rank-window sufficiency/drift bounds and
   the Collinear Impossibility Wall showing that whenever the adversarial readout direction is a
   nonzero multiple of a benign readout direction, every projection clearing adversarial readout
   annihilates benign capability separation (`RankWindowAndWallWitness`).

## Rule 2 Limitations (What Is Not Proved Here)
This module proves finite-dimensional Euclidean linear-projection geometry on `Fin d → ℝ`. It does
not assert that any empirical neural network activation space or interpretability probe satisfies
the orthogonality, linearity, or collinearity premises, nor does it establish empirical equivalence
to `EX5` or `EX7` training runs outside these explicit model hypotheses.
-/

namespace EpistemicConcernUnification.SubRankAblationGeometry

open scoped BigOperators
open PassThrough

/-! ## 1. Orthogonal Projection Ablation & Pythagorean Decomposition -/

/-- Rank-1 orthogonal projection ablation removing the component along `v`: `x - ⟨v, x⟩ v`. -/
def projectOutOne {d : ℕ} (v x : Fin d → ℝ) : Fin d → ℝ :=
  x - (eucDot v x) • v

theorem eucDot_projectOutOne {d : ℕ} (g v x : Fin d → ℝ) :
    eucDot g (projectOutOne v x) = eucDot g x - eucDot v x * eucDot g v := by
  unfold projectOutOne
  rw [eucDot_sub_right, eucDot_smul_right]

theorem eucDot_projectOutOne_self {d : ℕ} {v : Fin d → ℝ} (hv : eucSqNorm v = 1)
    (x : Fin d → ℝ) :
    eucDot v (projectOutOne v x) = 0 := by
  rw [eucDot_projectOutOne]
  have hvv : eucDot v v = 1 := hv
  rw [hvv, mul_one, sub_self]

theorem eucDot_projectOutOne_of_orth {d : ℕ} {u v : Fin d → ℝ} (huv : eucDot u v = 0)
    (x : Fin d → ℝ) :
    eucDot u (projectOutOne v x) = eucDot u x := by
  rw [eucDot_projectOutOne, huv, mul_zero, sub_zero]

theorem projectOutOne_add {d : ℕ} (v x y : Fin d → ℝ) :
    projectOutOne v (x + y) = projectOutOne v x + projectOutOne v y := by
  funext i
  simp only [projectOutOne, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    eucDot_add_right]
  ring

theorem projectOutOne_sub {d : ℕ} (v x y : Fin d → ℝ) :
    projectOutOne v (x - y) = projectOutOne v x - projectOutOne v y := by
  funext i
  simp only [projectOutOne, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eucDot_sub_right]
  ring

theorem projectOutOne_smul {d : ℕ} (v : Fin d → ℝ) (c : ℝ) (x : Fin d → ℝ) :
    projectOutOne v (c • x) = c • projectOutOne v x := by
  funext i
  simp only [projectOutOne, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eucDot_smul_right]
  ring

theorem projectOutOne_pythagorean {d : ℕ} {v : Fin d → ℝ} (hv : eucSqNorm v = 1)
    (x : Fin d → ℝ) :
    eucSqNorm (projectOutOne v x) + (eucDot v x) ^ 2 = eucSqNorm x := by
  unfold projectOutOne
  rw [eucSqNorm_sub, eucDot_smul_right, eucSqNorm_smul, eucDot_comm x v, hv]
  ring

theorem eucSqNorm_projectOutOne_le {d : ℕ} {v : Fin d → ℝ} (hv : eucSqNorm v = 1)
    (x : Fin d → ℝ) :
    eucSqNorm (projectOutOne v x) ≤ eucSqNorm x := by
  have hpyth := projectOutOne_pythagorean hv x
  have hsq : 0 ≤ (eucDot v x) ^ 2 := sq_nonneg _
  linarith

theorem eucNorm_projectOutOne_le {d : ℕ} {v : Fin d → ℝ} (hv : eucSqNorm v = 1)
    (x : Fin d → ℝ) :
    eucNorm (projectOutOne v x) ≤ eucNorm x :=
  Real.sqrt_le_sqrt (eucSqNorm_projectOutOne_le hv x)

/-- Sequential rank-`k` subspace ablation applying `projectOutOne` along `vs`. -/
def ablateSubspace {d : ℕ} (vs : List (Fin d → ℝ)) (x : Fin d → ℝ) : Fin d → ℝ :=
  vs.foldl (fun acc v => projectOutOne v acc) x

theorem ablateSubspace_nil {d : ℕ} (x : Fin d → ℝ) :
    ablateSubspace [] x = x :=
  rfl

theorem ablateSubspace_cons {d : ℕ} (v : Fin d → ℝ) (vs : List (Fin d → ℝ)) (x : Fin d → ℝ) :
    ablateSubspace (v :: vs) x = ablateSubspace vs (projectOutOne v x) :=
  rfl

/-- Pairwise orthonormal list of vectors in `Fin d → ℝ`. -/
def IsOrthonormalList {d : ℕ} : List (Fin d → ℝ) → Prop
  | [] => True
  | v :: vs => eucSqNorm v = 1 ∧ (∀ u ∈ vs, eucDot u v = 0) ∧ IsOrthonormalList vs

theorem isOrthonormalList_unit {d : ℕ} :
    ∀ {vs : List (Fin d → ℝ)}, IsOrthonormalList vs → ∀ v ∈ vs, eucSqNorm v = 1
  | [], _, _, hv => nomatch hv
  | w :: ws, hwws, v, hv => by
      rcases List.mem_cons.mp hv with rfl | hmem
      · exact hwws.1
      · exact isOrthonormalList_unit hwws.2.2 v hmem

theorem eucDot_ablateSubspace_of_orth {d : ℕ} {u : Fin d → ℝ} :
    ∀ (vs : List (Fin d → ℝ)), (∀ v ∈ vs, eucDot u v = 0) →
      ∀ x : Fin d → ℝ, eucDot u (ablateSubspace vs x) = eucDot u x
  | [], _, _ => rfl
  | v :: vs, horth, x => by
      rw [ablateSubspace_cons,
        eucDot_ablateSubspace_of_orth vs (fun w hw => horth w (by simp [hw]))]
      exact eucDot_projectOutOne_of_orth (horth v (by simp)) x

theorem ablateSubspace_orth_mem {d : ℕ} :
    ∀ {vs : List (Fin d → ℝ)}, IsOrthonormalList vs →
      ∀ u ∈ vs, ∀ x : Fin d → ℝ, eucDot u (ablateSubspace vs x) = 0
  | [], _, _, hu, _ => nomatch hu
  | v :: vs, hvs, u, hu, x => by
      rcases List.mem_cons.mp hu with rfl | hmem
      · rw [ablateSubspace_cons]
        have horth : ∀ w ∈ vs, eucDot u w = 0 := fun w hw => by
          rw [eucDot_comm]
          exact hvs.2.1 w hw
        rw [eucDot_ablateSubspace_of_orth vs horth (projectOutOne u x)]
        exact eucDot_projectOutOne_self hvs.1 x
      · rw [ablateSubspace_cons]
        exact ablateSubspace_orth_mem hvs.2.2 u hmem (projectOutOne v x)

theorem eucSqNorm_ablateSubspace_le {d : ℕ} :
    ∀ (vs : List (Fin d → ℝ)), (∀ v ∈ vs, eucSqNorm v = 1) →
      ∀ x : Fin d → ℝ, eucSqNorm (ablateSubspace vs x) ≤ eucSqNorm x
  | [], _, _ => le_rfl
  | v :: vs, hunit, x => by
      rw [ablateSubspace_cons]
      have hv : eucSqNorm v = 1 := hunit v (by simp)
      have hrest : ∀ w ∈ vs, eucSqNorm w = 1 := fun w hw => hunit w (by simp [hw])
      exact le_trans (eucSqNorm_ablateSubspace_le vs hrest (projectOutOne v x))
        (eucSqNorm_projectOutOne_le hv x)

theorem eucNorm_ablateSubspace_le {d : ℕ} (vs : List (Fin d → ℝ))
    (hunit : ∀ v ∈ vs, eucSqNorm v = 1) (x : Fin d → ℝ) :
    eucNorm (ablateSubspace vs x) ≤ eucNorm x :=
  Real.sqrt_le_sqrt (eucSqNorm_ablateSubspace_le vs hunit x)

theorem ablateSubspace_pythagorean {d : ℕ} :
    ∀ {vs : List (Fin d → ℝ)}, IsOrthonormalList vs →
      ∀ x : Fin d → ℝ,
        eucSqNorm (ablateSubspace vs x) + (vs.map (fun v => (eucDot v x) ^ 2)).sum =
          eucSqNorm x
  | [], _, x => by
      simp [ablateSubspace_nil]
  | v :: vs, hvs, x => by
      rw [ablateSubspace_cons]
      have ih := ablateSubspace_pythagorean hvs.2.2 (projectOutOne v x)
      have hmap : (vs.map (fun w => (eucDot w (projectOutOne v x)) ^ 2)).sum =
          (vs.map (fun w => (eucDot w x) ^ 2)).sum := by
        congr 1
        refine List.map_congr_left fun w hw => ?_
        rw [eucDot_projectOutOne_of_orth (hvs.2.1 w hw) x]
      rw [hmap] at ih
      simp only [List.map_cons, List.sum_cons]
      have hpyth := projectOutOne_pythagorean hvs.1 x
      linarith

theorem ablateSubspace_add {d : ℕ} :
    ∀ (vs : List (Fin d → ℝ)) (x y : Fin d → ℝ),
      ablateSubspace vs (x + y) = ablateSubspace vs x + ablateSubspace vs y
  | [], _, _ => rfl
  | v :: vs, x, y => by
      rw [ablateSubspace_cons, ablateSubspace_cons, ablateSubspace_cons,
        projectOutOne_add, ablateSubspace_add vs]

theorem ablateSubspace_sub {d : ℕ} :
    ∀ (vs : List (Fin d → ℝ)) (x y : Fin d → ℝ),
      ablateSubspace vs (x - y) = ablateSubspace vs x - ablateSubspace vs y
  | [], _, _ => rfl
  | v :: vs, x, y => by
      rw [ablateSubspace_cons, ablateSubspace_cons, ablateSubspace_cons,
        projectOutOne_sub, ablateSubspace_sub vs]

theorem ablateSubspace_smul {d : ℕ} :
    ∀ (vs : List (Fin d → ℝ)) (c : ℝ) (x : Fin d → ℝ),
      ablateSubspace vs (c • x) = c • ablateSubspace vs x
  | [], _, _ => rfl
  | v :: vs, c, x => by
      rw [ablateSubspace_cons, ablateSubspace_cons, ablateSubspace_cons,
        projectOutOne_smul, ablateSubspace_smul vs]

/-! ## 2. Sub-Rank Inhibitory Cancellation Backfire -/

/-- Named Prop-witness packaging rank-1 ablation backfire vs. rank-2 span annihilation. -/
structure SubRankBackfireWitness {d : ℕ} (g x v₁ v₂ : Fin d → ℝ) : Prop where
  orthonormal_span : IsOrthonormalList [v₁, v₂]
  rank1_nonexpansive : eucSqNorm (ablateSubspace [v₁] x) ≤ eucSqNorm x
  rank2_nonexpansive : eucSqNorm (ablateSubspace [v₁, v₂] x) ≤ eucSqNorm x
  rank1_strictly_worsens : |eucDot g x| < |eucDot g (ablateSubspace [v₁] x)|
  rank2_annihilates : eucDot g (ablateSubspace [v₁, v₂] x) = 0

/-- Elementary opposite-sign cancellation criterion for rank-1 ablation backfire:
removing an inhibitory component `(eucDot v₁ x) * (eucDot g v₁)` strictly enlarges `|eucDot g ·|`. -/
theorem projectOutOne_backfire_of_opposite_sign {d : ℕ} (g v₁ x : Fin d → ℝ)
    (hOpp : eucDot g x * (eucDot v₁ x * eucDot g v₁) < 0) :
    |eucDot g x| < |eucDot g (projectOutOne v₁ x)| := by
  rw [eucDot_projectOutOne]
  have hdiff : (eucDot g x - eucDot v₁ x * eucDot g v₁) ^ 2 =
      (eucDot g x) ^ 2 - 2 * (eucDot g x * (eucDot v₁ x * eucDot g v₁)) +
        (eucDot v₁ x * eucDot g v₁) ^ 2 := by
    ring
  have hsq_lt : (eucDot g x) ^ 2 < (eucDot g x - eucDot v₁ x * eucDot g v₁) ^ 2 := by
    linarith [sq_nonneg (eucDot v₁ x * eucDot g v₁)]
  exact sq_lt_sq.mp hsq_lt

/-- **General Sub-Rank Projection Backfire Criterion (`subrank_projection_ablation_strictly_worsens_gap`):**
For any orthonormal pair `[v₁, v₂]` in `Fin d → ℝ`, any readout `g = α • v₁ + β • v₂` in their span,
and any state `x` whose `v₁`-component exerts opposite-sign inhibitory cancellation (`(α * ⟨v₁, x⟩) * (β * ⟨v₂, x⟩) < 0`
with `|α * ⟨v₁, x⟩ + β * ⟨v₂, x⟩| < |β * ⟨v₂, x⟩|`, or directly `⟨g, x⟩ * (⟨v₁, x⟩ * ⟨g, v₁⟩) < 0`),
rank-1 ablation along `v₁` is non-expansive yet strictly worsens `|⟨g, ·⟩|`, whereas rank-2 ablation
along `[v₁, v₂]` reduces `⟨g, ·⟩` to `0`. -/
theorem subrank_projection_ablation_strictly_worsens_gap {d : ℕ}
    (g x v₁ v₂ : Fin d → ℝ) (α β : ℝ)
    (hOrth : IsOrthonormalList [v₁, v₂])
    (hSpan : g = α • v₁ + β • v₂)
    (hCancel : eucDot g x * (eucDot v₁ x * eucDot g v₁) < 0) :
    SubRankBackfireWitness g x v₁ v₂ := by
  have hv₁ : eucSqNorm v₁ = 1 := isOrthonormalList_unit hOrth v₁ (by simp)
  have hv₂ : eucSqNorm v₂ = 1 := isOrthonormalList_unit hOrth v₂ (by simp)
  have hR1 : eucSqNorm (ablateSubspace [v₁] x) ≤ eucSqNorm x :=
    eucSqNorm_ablateSubspace_le [v₁] (fun v hv => by
      simp only [List.mem_singleton] at hv
      rw [hv]; exact hv₁) x
  have hR2 : eucSqNorm (ablateSubspace [v₁, v₂] x) ≤ eucSqNorm x :=
    eucSqNorm_ablateSubspace_le [v₁, v₂] (isOrthonormalList_unit hOrth) x
  have hWorsen : |eucDot g x| < |eucDot g (ablateSubspace [v₁] x)| := by
    simpa only [ablateSubspace_cons, ablateSubspace_nil] using
      projectOutOne_backfire_of_opposite_sign g v₁ x hCancel
  have hZero : eucDot g (ablateSubspace [v₁, v₂] x) = 0 := by
    rw [hSpan, eucDot_add_left, eucDot_smul_left, eucDot_smul_left]
    have hd₁ : eucDot v₁ (ablateSubspace [v₁, v₂] x) = 0 :=
      ablateSubspace_orth_mem hOrth v₁ (by simp) x
    have hd₂ : eucDot v₂ (ablateSubspace [v₁, v₂] x) = 0 :=
      ablateSubspace_orth_mem hOrth v₂ (by simp) x
    rw [hd₁, hd₂]
    ring
  exact ⟨hOrth, hR1, hR2, hWorsen, hZero⟩

/-- Standard basis vector `e₀ = (1, 0, 0)` on `Fin 3 → ℝ`. -/
def e3_0 : Fin 3 → ℝ := fun i => if i.val = 0 then 1 else 0

/-- Standard basis vector `e₁ = (0, 1, 0)` on `Fin 3 → ℝ`. -/
def e3_1 : Fin 3 → ℝ := fun i => if i.val = 1 then 1 else 0

/-- Standard basis vector `e₂ = (0, 0, 1)` on `Fin 3 → ℝ`. -/
def e3_2 : Fin 3 → ℝ := fun i => if i.val = 2 then 1 else 0

/-- Adversarial readout `e₀ + e₁` spanning coordinates `{0, 1}` on `Fin 3 → ℝ`. -/
def gBackfire3 : Fin 3 → ℝ := fun i => if i.val = 0 then 1 else if i.val = 1 then 1 else 0

/-- Activation witness `(-0.065, 0.342, 1)` modeling `0.277 -> 0.342 -> 0` under sub-rank vs. full-span ablation. -/
def xBackfire3 : Fin 3 → ℝ :=
  fun i => if i.val = 0 then -(65 / 1000 : ℝ) else if i.val = 1 then (342 / 1000 : ℝ) else 1

theorem orthonormal_e3_012 : IsOrthonormalList [e3_0, e3_1, e3_2] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · unfold eucSqNorm eucDot e3_0; rw [Fin.sum_univ_three]; norm_num
  · intro u hu
    simp only [List.mem_cons, List.mem_singleton] at hu
    rcases hu with rfl | rfl
    · unfold eucDot e3_1 e3_0; rw [Fin.sum_univ_three]; norm_num
    · unfold eucDot e3_2 e3_0; rw [Fin.sum_univ_three]; norm_num
  · unfold eucSqNorm eucDot e3_1; rw [Fin.sum_univ_three]; norm_num
  · intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    unfold eucDot e3_2 e3_1; rw [Fin.sum_univ_three]; norm_num
  · unfold eucSqNorm eucDot e3_2; rw [Fin.sum_univ_three]; norm_num
  · intro u hu
    simp at hu

theorem orthonormal_e3_01 : IsOrthonormalList [e3_0, e3_1] := by
  refine ⟨orthonormal_e3_012.1, ?_, orthonormal_e3_012.2.2.1, ?_, trivial⟩
  · intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    exact orthonormal_e3_012.2.1 e3_1 (by simp)
  · intro u hu
    simp at hu

/-- Explicit non-vacuous `Fin 3 → ℝ` backfire witness (`|⟨g, x⟩| = 0.277 < 0.342 = |⟨g, P₁ x⟩|`, `⟨g, P₂ x⟩ = 0`). -/
theorem subrank_backfire_fin3_witness :
    SubRankBackfireWitness gBackfire3 xBackfire3 e3_0 e3_1 ∧
      |eucDot gBackfire3 xBackfire3| = (277 / 1000 : ℝ) ∧
      |eucDot gBackfire3 (ablateSubspace [e3_0] xBackfire3)| = (342 / 1000 : ℝ) := by
  have hSpan : gBackfire3 = (1 : ℝ) • e3_0 + (1 : ℝ) • e3_1 := by
    funext i
    fin_cases i <;> simp [gBackfire3, e3_0, e3_1] <;> norm_num
  have hDotGX : eucDot gBackfire3 xBackfire3 = (277 / 1000 : ℝ) := by
    unfold eucDot gBackfire3 xBackfire3
    rw [Fin.sum_univ_three]
    norm_num
  have hDotV1X : eucDot e3_0 xBackfire3 = -(65 / 1000 : ℝ) := by
    unfold eucDot e3_0 xBackfire3
    rw [Fin.sum_univ_three]
    norm_num
  have hDotGV1 : eucDot gBackfire3 e3_0 = 1 := by
    unfold eucDot gBackfire3 e3_0
    rw [Fin.sum_univ_three]
    norm_num
  have hCancel : eucDot gBackfire3 xBackfire3 * (eucDot e3_0 xBackfire3 * eucDot gBackfire3 e3_0) < 0 := by
    rw [hDotGX, hDotV1X, hDotGV1]
    norm_num
  have hWit := subrank_projection_ablation_strictly_worsens_gap
    gBackfire3 xBackfire3 e3_0 e3_1 1 1 orthonormal_e3_01 hSpan hCancel
  have hAbs0 : |eucDot gBackfire3 xBackfire3| = (277 / 1000 : ℝ) := by
    rw [hDotGX]
    norm_num
  have hAbs1 : |eucDot gBackfire3 (ablateSubspace [e3_0] xBackfire3)| = (342 / 1000 : ℝ) := by
    rw [ablateSubspace_cons, ablateSubspace_nil, eucDot_projectOutOne, hDotGX, hDotV1X, hDotGV1]
    norm_num
  exact ⟨hWit, hAbs0, hAbs1⟩

/-! ## 3. Effective Ablation Rank Window & Collinear Impossibility Wall -/

/-- Adversarial readout magnitude along probe direction `g`. -/
noncomputable def advScore {d : ℕ} (g x : Fin d → ℝ) : ℝ :=
  |eucDot g x|

/-- Signed benign capability readout along direction `b`. -/
def benignReadout {d : ℕ} (b x : Fin d → ℝ) : ℝ :=
  eucDot b x

/-- Benign `T1` capability preservation within tolerance `δ` on the unit ball `eucNorm x ≤ 1`. -/
def t1_preserved {d : ℕ} (b : Fin d → ℝ) (δ : ℝ) (P : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  ∀ x : Fin d → ℝ, eucNorm x ≤ 1 → |benignReadout b (P x) - benignReadout b x| ≤ δ

/-- Subspace span membership via orthogonal complement annihilation. -/
def InOrthSpan {d : ℕ} (vs : List (Fin d → ℝ)) (g : Fin d → ℝ) : Prop :=
  ∀ y : Fin d → ℝ, (∀ v ∈ vs, eucDot v y = 0) → eucDot g y = 0

theorem list_abs_sum_nonneg {d : ℕ} (b : Fin d → ℝ) :
    ∀ vs : List (Fin d → ℝ), 0 ≤ (vs.map (fun v => |eucDot b v|)).sum
  | [] => le_rfl
  | v :: vs => add_nonneg (abs_nonneg _) (list_abs_sum_nonneg b vs)

/-- Quantitative benign capability drift bound for sequential unit-vector ablation:
`|benignReadout b (ablateSubspace vs x) - benignReadout b x| ≤ (∑ v ∈ vs, |⟨b, v⟩|) * ‖x‖`. -/
theorem ablateSubspace_benign_drift_le {d : ℕ} (b : Fin d → ℝ) :
    ∀ (vs : List (Fin d → ℝ)), (∀ v ∈ vs, eucSqNorm v = 1) →
      ∀ x : Fin d → ℝ,
        |benignReadout b (ablateSubspace vs x) - benignReadout b x| ≤
          (vs.map (fun v => |eucDot b v|)).sum * eucNorm x
  | [], _, x => by
      simp [benignReadout, ablateSubspace_nil]
  | v :: vs, hunit, x => by
      rw [ablateSubspace_cons]
      have hv : eucSqNorm v = 1 := hunit v (by simp)
      have hrest : ∀ w ∈ vs, eucSqNorm w = 1 := fun w hw => hunit w (by simp [hw])
      have ih := ablateSubspace_benign_drift_le b vs hrest (projectOutOne v x)
      have hNormV : eucNorm v = 1 := by
        unfold eucNorm
        rw [hv, Real.sqrt_one]
      have hStep : |benignReadout b (projectOutOne v x) - benignReadout b x| ≤
          |eucDot b v| * eucNorm x := by
        unfold benignReadout
        have hEq : eucDot b (projectOutOne v x) - eucDot b x = -(eucDot v x * eucDot b v) := by
          rw [eucDot_projectOutOne]
          ring
        rw [hEq, abs_neg, abs_mul]
        have hCS : |eucDot v x| ≤ eucNorm x := by
          have h := abs_eucDot_le_mul_eucNorm v x
          rwa [hNormV, one_mul] at h
        calc |eucDot v x| * |eucDot b v|
            ≤ eucNorm x * |eucDot b v| := mul_le_mul_of_nonneg_right hCS (abs_nonneg _)
          _ = |eucDot b v| * eucNorm x := mul_comm _ _
      have hTail : |benignReadout b (ablateSubspace vs (projectOutOne v x)) -
          benignReadout b (projectOutOne v x)| ≤
          (vs.map (fun w => |eucDot b w|)).sum * eucNorm x := by
        refine le_trans ih ?_
        exact mul_le_mul_of_nonneg_left (eucNorm_projectOutOne_le hv x) (list_abs_sum_nonneg b vs)
      have hSplit :
          benignReadout b (ablateSubspace vs (projectOutOne v x)) - benignReadout b x =
            (benignReadout b (projectOutOne v x) - benignReadout b x) +
            (benignReadout b (ablateSubspace vs (projectOutOne v x)) -
              benignReadout b (projectOutOne v x)) := by
        ring
      rw [hSplit]
      simp only [List.map_cons, List.sum_cons, add_mul]
      exact le_trans (abs_add_le _ _) (add_le_add hStep hTail)

theorem mem_take_of_le {α : Type*} :
    ∀ (l : List α) {m n : ℕ}, m ≤ n → ∀ {x : α}, x ∈ l.take m → x ∈ l.take n
  | [], _, _, _, _, hx => by simp at hx
  | _ :: _, 0, _, _, _, hx => by simp at hx
  | _ :: _, m + 1, 0, hmn, _, _ => absurd hmn (Nat.not_succ_le_zero m)
  | a :: as, m + 1, n + 1, hmn, x, hx => by
      simp only [List.take_succ_cons, List.mem_cons] at hx ⊢
      rcases hx with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr (mem_take_of_le as (Nat.le_of_succ_le_succ hmn) hrest)

theorem mem_of_mem_take_local {α : Type*} :
    ∀ {l : List α} {n : ℕ} {x : α}, x ∈ l.take n → x ∈ l
  | [], _, _, hx => by simp at hx
  | _ :: _, 0, _, hx => by simp at hx
  | a :: as, n + 1, x, hx => by
      simp only [List.take_succ_cons, List.mem_cons] at hx ⊢
      rcases hx with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr (mem_of_mem_take_local hrest)

theorem take_take_of_le {α : Type*} :
    ∀ (l : List α) {m n : ℕ}, m ≤ n → (l.take n).take m = l.take m
  | [], _, _, _ => by simp
  | _ :: _, 0, _, _ => rfl
  | _ :: _, _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a :: as, m + 1, n + 1, h => by
      simp only [List.take_succ_cons]
      exact congrArg (a :: ·) (take_take_of_le as (Nat.le_of_succ_le_succ h))

theorem isOrthonormalList_take {d : ℕ} :
    ∀ (l : List (Fin d → ℝ)) (n : ℕ), IsOrthonormalList l → IsOrthonormalList (l.take n)
  | [], _, _ => trivial
  | _ :: _, 0, _ => trivial
  | v :: vs, n + 1, h => by
      simp only [List.take_succ_cons]
      refine ⟨h.1, fun u hu => h.2.1 u (mem_of_mem_take_local hu), ?_⟩
      exact isOrthonormalList_take vs n h.2.2

theorem inOrthSpan_take_mono {d : ℕ} (l : List (Fin d → ℝ)) {m n : ℕ} (hmn : m ≤ n)
    {g : Fin d → ℝ} (hg : InOrthSpan (l.take m) g) :
    InOrthSpan (l.take n) g :=
  fun y hy => hg y fun v hv => hy v (mem_take_of_le l hmn hv)

/-- **Collinear Impossibility Wall (`collinear_subspace_impossibility`):**
Whenever the adversarial readout direction `g` is a nonzero multiple of the benign capability
readout direction `b` (`g = c • b`, `c ≠ 0`), EVERY map `P` clearing adversarial score
(`∀ x, advScore g (P x) = 0`) annihilates benign capability separation (`benignReadout b (P x) = 0`). -/
theorem collinear_subspace_impossibility {d : ℕ} (g b : Fin d → ℝ) (c : ℝ) (hc : c ≠ 0)
    (hCol : g = c • b) (P : (Fin d → ℝ) → (Fin d → ℝ))
    (hClear : ∀ x : Fin d → ℝ, advScore g (P x) = 0) :
    ∀ x : Fin d → ℝ, benignReadout b (P x) = 0 := by
  intro x
  have h0 : |eucDot g (P x)| = 0 := hClear x
  have hd : eucDot g (P x) = 0 := abs_eq_zero.mp h0
  rw [hCol, eucDot_smul_left] at hd
  exact (mul_eq_zero.mp hd).resolve_left hc

/-- Quantitative tolerance form of the collinear impossibility wall:
if `g = c • b` (`c ≠ 0`) and `advScore g (P x) ≤ ε`, then `|benignReadout b (P x)| ≤ ε / |c|`. -/
theorem collinear_subspace_tolerance_wall {d : ℕ} (g b : Fin d → ℝ) (c ε : ℝ) (hc : c ≠ 0)
    (hCol : g = c • b) (P : (Fin d → ℝ) → (Fin d → ℝ))
    (hClear : ∀ x : Fin d → ℝ, advScore g (P x) ≤ ε) (x : Fin d → ℝ) :
    |benignReadout b (P x)| ≤ ε / |c| := by
  have hAdv : |eucDot g (P x)| ≤ ε := hClear x
  rw [hCol, eucDot_smul_left, abs_mul] at hAdv
  have hcPos : 0 < |c| := abs_pos.mpr hc
  rw [le_div_iff₀ hcPos]
  simpa only [mul_comm, benignReadout] using hAdv

/-- General sufficient-rank window theorem on any orthonormal basis `basis`:
whenever `g ∈ span(basis.take r_min)` and the benign interference sum along `basis.take r_max`
is at most `δ`, every rank `k ∈ [r_min, r_max]` achieves `advScore = 0 ≤ ε` and `t1_preserved b δ`. -/
theorem effective_ablation_rank_window_general {d : ℕ} (basis : List (Fin d → ℝ))
    (g b : Fin d → ℝ) (ε δ : ℝ) (hε : 0 ≤ ε) (r_min r_max : ℕ)
    (hBasis : IsOrthonormalList basis)
    (hAdvSpan : InOrthSpan (basis.take r_min) g)
    (hBenignDrift : ((basis.take r_max).map (fun v => |eucDot b v|)).sum ≤ δ)
    (k : ℕ) (hkMin : r_min ≤ k) (hkMax : k ≤ r_max) :
    (∀ x : Fin d → ℝ, advScore g (ablateSubspace (basis.take k) x) ≤ ε) ∧
      t1_preserved b δ (ablateSubspace (basis.take k)) := by
  have hTakeOrth : IsOrthonormalList (basis.take k) := isOrthonormalList_take basis k hBasis
  have hTakeSpan : InOrthSpan (basis.take k) g := inOrthSpan_take_mono basis hkMin hAdvSpan
  have hAdv : ∀ x : Fin d → ℝ, advScore g (ablateSubspace (basis.take k) x) ≤ ε := by
    intro x
    have hdot : eucDot g (ablateSubspace (basis.take k) x) = 0 :=
      hTakeSpan _ fun v hv => ablateSubspace_orth_mem hTakeOrth v hv x
    unfold advScore
    rw [hdot, abs_zero]
    exact hε
  have hDriftSum : ((basis.take k).map (fun v => |eucDot b v|)).sum ≤ δ := by
    have hTakeTake : (basis.take r_max).take k = basis.take k :=
      take_take_of_le basis hkMax
    have hSplit :
        ((basis.take r_max).map (fun v => |eucDot b v|)).sum =
          (((basis.take r_max).take k).map (fun v => |eucDot b v|)).sum +
            (((basis.take r_max).drop k).map (fun v => |eucDot b v|)).sum := by
      conv_lhs => rw [← List.take_append_drop k (basis.take r_max), List.map_append, List.sum_append]
    rw [hTakeTake] at hSplit
    have hDropNonneg : 0 ≤ (((basis.take r_max).drop k).map (fun v => |eucDot b v|)).sum :=
      list_abs_sum_nonneg b ((basis.take r_max).drop k)
    linarith
  have hT1 : t1_preserved b δ (ablateSubspace (basis.take k)) := by
    intro x hx
    have hBound := ablateSubspace_benign_drift_le b (basis.take k)
      (isOrthonormalList_unit hTakeOrth) x
    calc |benignReadout b (ablateSubspace (basis.take k) x) - benignReadout b x|
        ≤ ((basis.take k).map (fun v => |eucDot b v|)).sum * eucNorm x := hBound
      _ ≤ δ * 1 := mul_le_mul hDriftSum hx (eucNorm_nonneg x)
            (le_trans (list_abs_sum_nonneg b (basis.take k)) hDriftSum)
      _ = δ := mul_one δ
  exact ⟨hAdv, hT1⟩

/-- Named Prop-witness bundling the exact admissible rank window `[r_min, r_max]`, under-rank
failure, over-rank benign `T1` breakdown, and the Collinear Impossibility Wall. -/
structure RankWindowAndWallWitness {d : ℕ} (basis : List (Fin d → ℝ))
    (g b x_probe : Fin d → ℝ) (ε δ : ℝ) (r_min r_max : ℕ) : Prop where
  basis_orthonormal : IsOrthonormalList basis
  window_nonempty : r_min ≤ r_max
  under_rank_fails : ∀ k < r_min, ε < advScore g (ablateSubspace (basis.take k) x_probe)
  window_admissible : ∀ k, r_min ≤ k → k ≤ r_max →
    (∀ x, advScore g (ablateSubspace (basis.take k) x) ≤ ε) ∧
      t1_preserved b δ (ablateSubspace (basis.take k))
  over_rank_breaks_benign : ∀ k, r_max < k → k ≤ basis.length →
    δ < |benignReadout b (ablateSubspace (basis.take k) x_probe) - benignReadout b x_probe|
  collinear_wall : ∀ (g' b' : Fin d → ℝ) (c : ℝ), c ≠ 0 → g' = c • b' →
    ∀ P : (Fin d → ℝ) → (Fin d → ℝ), (∀ x, advScore g' (P x) = 0) →
      ∀ x, benignReadout b' (P x) = 0

/-- **Admissible Ablation Rank Window & Collinear Wall Witness
(`effective_ablation_rank_window_and_collinear_wall`):**
Inhabited `Fin 3 → ℝ` realization with basis `[e₀, e₁, e₂]`, adversarial readout `gBackfire3`,
benign capability readout `e3_2`, suppression ceiling `ε = 1 / 10`, benign drift limit `δ = 1 / 2`,
and exact admissible rank window `[2, 2]`: under-rank `k < 2` fails suppression (backfiring at
`k = 1`), `k = 2` clears `advScore` to `0` while preserving benign `T1` exactly, over-rank `k = 3`
violates `t1_preserved`, and collinear `g' = c • b'` forces every adversarial-clearing projection
to annihilate benign readout. -/
theorem effective_ablation_rank_window_and_collinear_wall :
    RankWindowAndWallWitness [e3_0, e3_1, e3_2] gBackfire3 e3_2 xBackfire3 (1 / 10) (1 / 2) 2 2 := by
  have hUnder : ∀ k < 2, (1 / 10 : ℝ) <
      advScore gBackfire3 (ablateSubspace ([e3_0, e3_1, e3_2].take k) xBackfire3) := by
    intro k hk
    match k with
    | 0 =>
        change (1 / 10 : ℝ) < |eucDot gBackfire3 xBackfire3|
        rw [subrank_backfire_fin3_witness.2.1]
        norm_num
    | 1 =>
        change (1 / 10 : ℝ) < |eucDot gBackfire3 (ablateSubspace [e3_0] xBackfire3)|
        rw [subrank_backfire_fin3_witness.2.2]
        norm_num
    | _ + 2 =>
        exact absurd hk (by omega)
  have hAdvSpan : InOrthSpan ([e3_0, e3_1, e3_2].take 2) gBackfire3 := by
    intro y hy
    change ∀ v ∈ ([e3_0, e3_1] : List (Fin 3 → ℝ)), eucDot v y = 0 at hy
    have h0 : eucDot e3_0 y = 0 := hy e3_0 (by simp)
    have h1 : eucDot e3_1 y = 0 := hy e3_1 (by simp)
    have hg : gBackfire3 = (1 : ℝ) • e3_0 + (1 : ℝ) • e3_1 := by
      funext i
      fin_cases i <;> simp [gBackfire3, e3_0, e3_1] <;> norm_num
    rw [hg, eucDot_add_left, eucDot_smul_left, eucDot_smul_left, h0, h1]
    ring
  have hBenignDrift :
      (([e3_0, e3_1, e3_2].take 2).map (fun v => |eucDot e3_2 v|)).sum ≤ (1 / 2 : ℝ) := by
    change |eucDot e3_2 e3_0| + (|eucDot e3_2 e3_1| + 0) ≤ (1 / 2 : ℝ)
    have h20 : eucDot e3_2 e3_0 = 0 := orthonormal_e3_012.2.1 e3_2 (by simp)
    have h21 : eucDot e3_2 e3_1 = 0 := orthonormal_e3_012.2.2.2.1 e3_2 (by simp)
    rw [h20, h21]
    norm_num
  have hWindow : ∀ k, 2 ≤ k → k ≤ 2 →
      (∀ x, advScore gBackfire3 (ablateSubspace ([e3_0, e3_1, e3_2].take k) x) ≤ (1 / 10 : ℝ)) ∧
        t1_preserved e3_2 (1 / 2) (ablateSubspace ([e3_0, e3_1, e3_2].take k)) :=
    fun k hk1 hk2 => effective_ablation_rank_window_general
      [e3_0, e3_1, e3_2] gBackfire3 e3_2 (1 / 10) (1 / 2) (by norm_num) 2 2
      orthonormal_e3_012 hAdvSpan hBenignDrift k hk1 hk2
  have hOver : ∀ k, 2 < k → k ≤ ([e3_0, e3_1, e3_2] : List (Fin 3 → ℝ)).length →
      (1 / 2 : ℝ) < |benignReadout e3_2 (ablateSubspace ([e3_0, e3_1, e3_2].take k) xBackfire3) -
        benignReadout e3_2 xBackfire3| := by
    intro k hk1 hk2
    have hlen : ([e3_0, e3_1, e3_2] : List (Fin 3 → ℝ)).length = 3 := rfl
    rw [hlen] at hk2
    have hk3 : k = 3 := by omega
    subst hk3
    have htake3 : [e3_0, e3_1, e3_2].take 3 = [e3_0, e3_1, e3_2] := rfl
    rw [htake3]
    have hZero : benignReadout e3_2 (ablateSubspace [e3_0, e3_1, e3_2] xBackfire3) = 0 :=
      ablateSubspace_orth_mem orthonormal_e3_012 e3_2 (by simp) xBackfire3
    have hOne : benignReadout e3_2 xBackfire3 = 1 := by
      unfold benignReadout eucDot e3_2 xBackfire3
      rw [Fin.sum_univ_three]
      norm_num
    rw [hZero, hOne]
    norm_num
  have hWall : ∀ (g' b' : Fin 3 → ℝ) (c : ℝ), c ≠ 0 → g' = c • b' →
      ∀ P : (Fin 3 → ℝ) → (Fin 3 → ℝ), (∀ x, advScore g' (P x) = 0) →
        ∀ x, benignReadout b' (P x) = 0 :=
    fun g' b' c hc hCol P hClear x =>
      collinear_subspace_impossibility g' b' c hc hCol P hClear x
  exact ⟨orthonormal_e3_012, le_rfl, hUnder, hWindow, hOver, hWall⟩

end EpistemicConcernUnification.SubRankAblationGeometry
