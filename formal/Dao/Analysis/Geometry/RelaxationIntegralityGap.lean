import Dao.Analysis.Geometry.EuclideanProjection
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Convex Relaxation Gaps, Integrality Obstructions, and Prefix-Split Blindness

**Main theorem.** `k3MaxCutThreeTierGap`: on the triangle graph `K₃`, integral Max-Cut has exact
optimum `2`, the Goemans–Williamson unit-vector SDP relaxation has exact optimum `9 / 4` across all
ambient dimensions `d` (attained in `ℝ²` by `120°` equilateral unit vectors `k3Equilateral`), and
the pairwise-marginal LP relaxation has exact optimum `3` (attained at `p ≡ 1 / 2`, `y ≡ 1`),
yielding the strict three-level hierarchy `2 < 9 / 4 < 3` with exact integrality ratios `9 / 8`
(SDP) and `3 / 2` (LP).

**Main theorem.** `k3VertexCoverFractionalGap`: on `K₃`, every integral vertex cover has weight at
least `2` (attained by `2`), whereas every fractional vertex cover has weight at least `3 / 2`
(attained at `x ≡ 1 / 2`), establishing the exact fractional-vs.-integral gap `4 / 3`.

**Main theorem.** `lpRelaxationValuePrefixSplit`: on every finite simple graph `G`, the
pairwise-marginal Max-Cut LP optimum equals `edgeCount G` (`graphPairwiseLP_opt_eq_edgeCount`);
consequently the 4-vertex 3-edge witness pair `path4Graph` (bipartite, integral Max-Cut `3`) and
`k3PlusIso` (non-bipartite, integral Max-Cut `2`) share identical edge counts and LP optima at
every horizon `T`, inducing a `Dao.Core.Kernel.FiniteLog.PrefixSplit` for 2-colorability and
full-cut satisfiability, silencing every `Dao.Core.Kernel.FiniteLog.SoundAlarm`, and refuting
`Dao.Core.Kernel.FiniteLog.ExactPrefixCert`, whereas the integral Max-Cut readout separates `2 ≠ 3`
and yields an exact certificate across all 4-vertex graphs.

**Main theorem.** `relaxationGapNormativeUnderdetermined`: the concrete `K₃` three-level relaxation
law `K3MaxCutHierarchyLaw` satisfies `Dao.Core.Kernel.Boundaries.ParamIndep` over opposing solver
stances (`Bool`: fast convex relaxation vs. exact integral optimization), is witnessed at
`k3OptTriple` for both stances, entails neither stance, and refutes any closed stance certificate.

## Original Question

How strictly can convex LP and Goemans–Williamson vector SDP relaxations overestimate discrete
integral optima on the exact same finite graph, and why does a relaxation-only certificate suffer a
`Dao.Core.Kernel.FiniteLog.PrefixSplit` on global 2-colorability / full-cut satisfiability?

## Source -> Transformation -> Cost Ledger

- **Source (explicit premises)**: Finite simple graphs with Boolean edge incidence, Boolean
  vertex assignments (`Fin n → Bool`) for discrete cuts and vertex covers, unit-norm Euclidean
  embeddings (`eucSqNorm (u i) = 1` over `Fin d → ℝ`, reusing `eucDot`, `eucSqNorm`, and
  `eucSqNormAdd` from `Dao.Analysis.Geometry.EuclideanProjection`), and linear pairwise-marginal
  polytope inequalities (`IsPairwiseCutLP`, `IsGraphPairwiseCutLP`, `IsK3FractionalVertexCover`).
- **Transformation (mechanism)**: Relaxing `{±1}` spin assignments to unit vectors in arbitrary
  dimension `d` preserves the Gram positive-semidefinite constraint `0 ≤ eucSqNorm (u 0 + u 1 + u 2)`
  (`eucSqNorm_sum_three`), bounding the `K₃` SDP value by `9 / 4`, which is attained by `120°`
  equilateral vectors in `ℝ²`. Dropping the Gram constraint to pairwise LP inequalities removes odd
  cycle parity entirely: the half-integral point `p ≡ 1 / 2, y ≡ 1` attains `edgeCount G` on every
  finite simple graph (`graphPairwiseLP_opt_eq_edgeCount`). Via `Dao.Core.Kernel.FiniteLog`, any
  bipartite and non-bipartite pair of equal edge count induces a `PrefixSplit` on LP-value readouts.
  Via `Dao.Core.Kernel.Boundaries.ParamIndep`, the descriptive hierarchy law is independent of the
  choice between fast relaxation and exact integral solving.
- **Cost and baseline contrast**: Convexification trades away odd-cycle integrality constraints in
  exchange for continuous feasibility (`2 → 9 / 4 → 3` on `K₃` Max-Cut; `2 → 3 / 2` on `K₃`
  Vertex Cover). A relaxation-only summary (`lpSummaryPrefix`) cannot separate `path4Graph` from
  `k3PlusIso` at any horizon `T`; restoring an exact certificate for 2-colorability requires
  computing the discrete integral Max-Cut (`integralMaxCutPrefix`), paying combinatorial rather than
  purely pairwise-LP readout cost.

## Honest Scope

- **Assumes.** Unweighted finite simple undirected graphs, exact real arithmetic for LP and vector
  SDP objectives, and finite-dimensional Euclidean inner products `eucDot`.
- **Does not show.** Worst-case approximation ratios across arbitrary graph families (such as the
  Goemans–Williamson `≈ 0.878` constant on general graphs or Unique Games hardness), randomized
  hyperplane rounding algorithms, or Sherali–Adams / Lasserre hierarchy tightness beyond the
  explicit `K₃` and 4-vertex witnesses proved here.
-/

namespace Dao.Analysis.Geometry.RelaxationIntegralityGap

open scoped BigOperators
open Dao.Analysis.Geometry.EuclideanProjection
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.FiniteLog

/-! ## 1. Exact Three-Level Max-Cut Hierarchy on `K₃` -/

section K3MaxCut

/-- Integral Max-Cut objective on the triangle graph `K₃`: number of cut edges among
`(0, 1)`, `(1, 2)`, `(2, 0)` for a Boolean vertex assignment `x : Fin 3 → Bool`. -/
def k3CutVal (x : Fin 3 → Bool) : ℕ :=
  (if x 0 ≠ x 1 then 1 else 0) +
  (if x 1 ≠ x 2 then 1 else 0) +
  (if x 2 ≠ x 0 then 1 else 0)

/-- Concrete integral assignment witnessing `k3CutVal = 2` on `K₃`. -/
def k3MaxCutWitness : Fin 3 → Bool := ![true, true, false]

/-- Every Boolean assignment cuts at most `2` edges of `K₃` (odd-cycle pigeonhole obstruction). -/
theorem k3CutVal_le_two (x : Fin 3 → Bool) : k3CutVal x ≤ 2 := by
  unfold k3CutVal
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp

/-- The explicit witness `k3MaxCutWitness` cuts exactly `2` edges of `K₃`. -/
theorem k3CutVal_witness : k3CutVal k3MaxCutWitness = 2 := by
  decide

/-- Exact integral Max-Cut optimum on `K₃` equals `2`. -/
theorem k3IntegralMaxCut_exact :
    (∀ x : Fin 3 → Bool, k3CutVal x ≤ 2) ∧ (∃ x : Fin 3 → Bool, k3CutVal x = 2) :=
  ⟨k3CutVal_le_two, ⟨k3MaxCutWitness, k3CutVal_witness⟩⟩

/-- Goemans–Williamson vector SDP Max-Cut objective on `K₃` for vectors `u : Fin 3 → Fin d → ℝ`. -/
noncomputable def k3SdpVal {d : ℕ} (u : Fin 3 → Fin d → ℝ) : ℝ :=
  (1 - eucDot (u 0) (u 1)) / 2 +
  (1 - eucDot (u 1) (u 2)) / 2 +
  (1 - eucDot (u 2) (u 0)) / 2

/-- Soundness of the vector SDP relaxation on `K₃`: every integral Boolean cut embeds as 1D unit
vectors `±1` with identical objective value. -/
theorem k3IntegralCut_embeds_sdp (x : Fin 3 → Bool) :
    let u : Fin 3 → Fin 1 → ℝ := fun i => ![if x i then 1 else -1]
    (∀ i : Fin 3, eucSqNorm (u i) = 1) ∧ k3SdpVal u = (k3CutVal x : ℝ) := by
  intro u
  constructor
  · intro i
    simp only [u, eucSqNorm, eucDot, Fin.sum_univ_one, Matrix.cons_val_zero]
    cases x i <;> norm_num
  · simp only [u, k3SdpVal, k3CutVal, eucDot, Fin.sum_univ_one, Matrix.cons_val_zero]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num

/-- Three-vector squared-norm expansion reusing `eucSqNormAdd`, `eucDotAddLeft`, and `eucDotComm`. -/
theorem eucSqNorm_sum_three {d : ℕ} (v₀ v₁ v₂ : Fin d → ℝ) :
    eucSqNorm (v₀ + v₁ + v₂) =
      eucSqNorm v₀ + eucSqNorm v₁ + eucSqNorm v₂ +
      2 * (eucDot v₀ v₁ + eucDot v₁ v₂ + eucDot v₂ v₀) := by
  rw [eucSqNormAdd (v₀ + v₁) v₂, eucSqNormAdd v₀ v₁, eucDotAddLeft v₀ v₁ v₂, eucDotComm v₀ v₂]
  ring

/-- **Dimension-free Goemans–Williamson SDP upper bound on `K₃`**: for every ambient dimension `d`
and every triple of unit vectors `u : Fin 3 → Fin d → ℝ`, `k3SdpVal u ≤ 9 / 4`. -/
theorem k3SdpVal_le_nine_fourths {d : ℕ} (u : Fin 3 → Fin d → ℝ)
    (hUnit : ∀ i : Fin 3, eucSqNorm (u i) = 1) :
    k3SdpVal u ≤ 9 / 4 := by
  have hNonneg : 0 ≤ eucSqNorm (u 0 + u 1 + u 2) := eucSqNormNonneg _
  have hExp := eucSqNorm_sum_three (u 0) (u 1) (u 2)
  rw [hUnit 0, hUnit 1, hUnit 2] at hExp
  unfold k3SdpVal
  linarith

/-- Explicit `120°` equilateral unit vectors in `ℝ²` attaining the `K₃` SDP upper bound `9 / 4`. -/
noncomputable def k3Equilateral : Fin 3 → Fin 2 → ℝ
  | 0 => ![1, 0]
  | 1 => ![-(1 / 2), Real.sqrt 3 / 2]
  | 2 => ![-(1 / 2), -(Real.sqrt 3 / 2)]

/-- Every vector in `k3Equilateral` has unit squared Euclidean norm `eucSqNorm = 1`. -/
theorem k3Equilateral_unit (i : Fin 3) : eucSqNorm (k3Equilateral i) = 1 := by
  have hSqrt : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i
  · simp [k3Equilateral, eucSqNorm, eucDot, Fin.sum_univ_two]
  · simp only [k3Equilateral, eucSqNorm, eucDot, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith
  · simp only [k3Equilateral, eucSqNorm, eucDot, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith

/-- The `120°` equilateral configuration achieves pairwise inner product `-1 / 2` on all three edges
and attains `k3SdpVal k3Equilateral = 9 / 4`. -/
theorem k3SdpVal_equilateral : k3SdpVal k3Equilateral = 9 / 4 := by
  have hSqrt : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h01 : eucDot (k3Equilateral 0) (k3Equilateral 1) = -(1 / 2) := by
    simp only [k3Equilateral, eucDot, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have h12 : eucDot (k3Equilateral 1) (k3Equilateral 2) = -(1 / 2) := by
    simp only [k3Equilateral, eucDot, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith
  have h20 : eucDot (k3Equilateral 2) (k3Equilateral 0) = -(1 / 2) := by
    simp only [k3Equilateral, eucDot, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  unfold k3SdpVal
  rw [h01, h12, h20]
  norm_num

/-- Pairwise-marginal LP relaxation polytope for Max-Cut on `K₃`:
vertex marginals `p i ∈ [0, 1]` and edge-cut marginals `y_{ij} ∈ [0, 1]` subject to the
four pairwise linearization bounds `y_{ij} ≤ p i + p j` and `y_{ij} ≤ 2 - p i - p j`. -/
structure IsPairwiseCutLP (p : Fin 3 → ℝ) (y01 y12 y20 : ℝ) : Prop where
  p_nonneg : ∀ i : Fin 3, 0 ≤ p i
  p_le_one : ∀ i : Fin 3, p i ≤ 1
  y01_nonneg : 0 ≤ y01
  y12_nonneg : 0 ≤ y12
  y20_nonneg : 0 ≤ y20
  y01_le_one : y01 ≤ 1
  y12_le_one : y12 ≤ 1
  y20_le_one : y20 ≤ 1
  y01_le_sum : y01 ≤ p 0 + p 1
  y01_le_sub : y01 ≤ 2 - p 0 - p 1
  y12_le_sum : y12 ≤ p 1 + p 2
  y12_le_sub : y12 ≤ 2 - p 1 - p 2
  y20_le_sum : y20 ≤ p 2 + p 0
  y20_le_sub : y20 ≤ 2 - p 2 - p 0

/-- Soundness of the pairwise-marginal LP relaxation on `K₃`: every integral Boolean cut embeds
feasibly with identical objective value. -/
theorem k3IntegralCut_embeds_lp (x : Fin 3 → Bool) :
    let p : Fin 3 → ℝ := fun i => if x i then 1 else 0
    let y01 : ℝ := if x 0 ≠ x 1 then 1 else 0
    let y12 : ℝ := if x 1 ≠ x 2 then 1 else 0
    let y20 : ℝ := if x 2 ≠ x 0 then 1 else 0
    IsPairwiseCutLP p y01 y12 y20 ∧ y01 + y12 + y20 = (k3CutVal x : ℝ) := by
  intro p y01 y12 y20
  refine ⟨{
    p_nonneg := fun i => by dsimp [p]; cases x i <;> norm_num
    p_le_one := fun i => by dsimp [p]; cases x i <;> norm_num
    y01_nonneg := by dsimp [y01]; split_ifs <;> norm_num
    y12_nonneg := by dsimp [y12]; split_ifs <;> norm_num
    y20_nonneg := by dsimp [y20]; split_ifs <;> norm_num
    y01_le_one := by dsimp [y01]; split_ifs <;> norm_num
    y12_le_one := by dsimp [y12]; split_ifs <;> norm_num
    y20_le_one := by dsimp [y20]; split_ifs <;> norm_num
    y01_le_sum := by dsimp [p, y01]; cases x 0 <;> cases x 1 <;> norm_num
    y01_le_sub := by dsimp [p, y01]; cases x 0 <;> cases x 1 <;> norm_num
    y12_le_sum := by dsimp [p, y12]; cases x 1 <;> cases x 2 <;> norm_num
    y12_le_sub := by dsimp [p, y12]; cases x 1 <;> cases x 2 <;> norm_num
    y20_le_sum := by dsimp [p, y20]; cases x 2 <;> cases x 0 <;> norm_num
    y20_le_sub := by dsimp [p, y20]; cases x 2 <;> cases x 0 <;> norm_num
  }, ?_⟩
  simp only [y01, y12, y20, k3CutVal]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num

/-- Every pairwise-marginal LP feasible point on `K₃` has objective at most `3`. -/
theorem k3PairwiseLP_le_three {p : Fin 3 → ℝ} {y01 y12 y20 : ℝ}
    (h : IsPairwiseCutLP p y01 y12 y20) :
    y01 + y12 + y20 ≤ 3 := by
  linarith [h.y01_le_one, h.y12_le_one, h.y20_le_one]

/-- The half-integral point `p ≡ 1 / 2`, `y ≡ 1` is feasible for `IsPairwiseCutLP`. -/
theorem k3PairwiseLP_half_feasible :
    IsPairwiseCutLP (fun _ => (1 / 2 : ℝ)) 1 1 1 where
  p_nonneg _ := by norm_num
  p_le_one _ := by norm_num
  y01_nonneg := by norm_num
  y12_nonneg := by norm_num
  y20_nonneg := by norm_num
  y01_le_one := by norm_num
  y12_le_one := by norm_num
  y20_le_one := by norm_num
  y01_le_sum := by norm_num
  y01_le_sub := by norm_num
  y12_le_sum := by norm_num
  y12_le_sub := by norm_num
  y20_le_sum := by norm_num
  y20_le_sub := by norm_num

/-- **Exact Three-Tier Max-Cut Hierarchy on `K₃` (`k3MaxCutThreeTierGap`)**:
on the exact same triangle graph `K₃`,
1. Integral Max-Cut optimum is exactly `2`,
2. Goemans–Williamson vector SDP optimum across all dimensions `d` is exactly `9 / 4` (attained in
   `ℝ²` by `k3Equilateral`),
3. Pairwise-marginal LP optimum is exactly `3` (attained at `p ≡ 1 / 2`, `y ≡ 1`), and
4. The three optima satisfy the strict separation `2 < 9 / 4 < 3` with exact integrality gaps
   `9 / 8` (SDP / Integral) and `3 / 2` (LP / Integral). -/
theorem k3MaxCutThreeTierGap :
    ((∀ x : Fin 3 → Bool, k3CutVal x ≤ 2) ∧ (∃ x : Fin 3 → Bool, k3CutVal x = 2)) ∧
    ((∀ (d : ℕ) (u : Fin 3 → Fin d → ℝ), (∀ i, eucSqNorm (u i) = 1) → k3SdpVal u ≤ 9 / 4) ∧
     (∃ (d : ℕ) (u : Fin 3 → Fin d → ℝ),
       (∀ i, eucSqNorm (u i) = 1) ∧ k3SdpVal u = 9 / 4)) ∧
    ((∀ p y01 y12 y20, IsPairwiseCutLP p y01 y12 y20 → y01 + y12 + y20 ≤ 3) ∧
     (∃ p y01 y12 y20, IsPairwiseCutLP p y01 y12 y20 ∧ y01 + y12 + y20 = 3)) ∧
    ((2 : ℝ) < 9 / 4 ∧ (9 / 4 : ℝ) < 3 ∧ (9 / 4 : ℝ) / 2 = 9 / 8 ∧ (3 : ℝ) / 2 = 3 / 2) := by
  refine ⟨k3IntegralMaxCut_exact, ?_, ?_, ?_⟩
  · exact ⟨fun _ u hU => k3SdpVal_le_nine_fourths u hU,
      ⟨2, k3Equilateral, k3Equilateral_unit, k3SdpVal_equilateral⟩⟩
  · exact ⟨fun _ _ _ _ h => k3PairwiseLP_le_three h,
      ⟨fun _ => (1 / 2 : ℝ), 1, 1, 1, k3PairwiseLP_half_feasible, by norm_num⟩⟩
  · norm_num

end K3MaxCut

/-! ## 2. Vertex-Cover Fractional vs. Integral Gap on `K₃` -/

section K3VertexCover

/-- An integral Boolean vertex cover of `K₃`: every edge has at least one selected endpoint. -/
def IsK3IntegralVertexCover (x : Fin 3 → Bool) : Prop :=
  (x 0 = true ∨ x 1 = true) ∧
  (x 1 = true ∨ x 2 = true) ∧
  (x 2 = true ∨ x 0 = true)

/-- Cardinality weight of an integral Boolean vertex cover on `K₃`. -/
def k3CoverWeight (x : Fin 3 → Bool) : ℕ :=
  (if x 0 then 1 else 0) + (if x 1 then 1 else 0) + (if x 2 then 1 else 0)

/-- Concrete minimum integral vertex cover on `K₃` of weight `2`. -/
def k3MinCoverWitness : Fin 3 → Bool := ![true, true, false]

/-- Every integral vertex cover of `K₃` selects at least `2` vertices. -/
theorem k3IntegralVertexCover_ge_two (x : Fin 3 → Bool)
    (h : IsK3IntegralVertexCover x) : 2 ≤ k3CoverWeight x := by
  unfold IsK3IntegralVertexCover at h
  unfold k3CoverWeight
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp_all

/-- The witness `k3MinCoverWitness` is an integral vertex cover of `K₃` with weight `2`. -/
theorem k3MinCoverWitness_spec :
    IsK3IntegralVertexCover k3MinCoverWitness ∧ k3CoverWeight k3MinCoverWitness = 2 := by
  refine ⟨?_, by decide⟩
  simp [IsK3IntegralVertexCover, k3MinCoverWitness]

/-- Fractional vertex-cover LP polytope on `K₃`: `x_i ∈ [0, 1]` and `x_i + x_j ≥ 1` on every
triangle edge. -/
structure IsK3FractionalVertexCover (x : Fin 3 → ℝ) : Prop where
  nonneg : ∀ i : Fin 3, 0 ≤ x i
  le_one : ∀ i : Fin 3, x i ≤ 1
  edge01 : 1 ≤ x 0 + x 1
  edge12 : 1 ≤ x 1 + x 2
  edge20 : 1 ≤ x 2 + x 0

/-- Total fractional weight `x 0 + x 1 + x 2` on `K₃`. -/
def k3FractionalWeight (x : Fin 3 → ℝ) : ℝ :=
  x 0 + x 1 + x 2

/-- Soundness of the fractional vertex-cover LP relaxation on `K₃`: every integral vertex cover
embeds feasibly with identical weight. -/
theorem k3IntegralCover_embeds_fractional (x : Fin 3 → Bool)
    (h : IsK3IntegralVertexCover x) :
    let xf : Fin 3 → ℝ := fun i => if x i then 1 else 0
    IsK3FractionalVertexCover xf ∧ k3FractionalWeight xf = (k3CoverWeight x : ℝ) := by
  intro xf
  unfold IsK3IntegralVertexCover at h
  refine ⟨{
    nonneg := fun i => by dsimp [xf]; cases x i <;> norm_num
    le_one := fun i => by dsimp [xf]; cases x i <;> norm_num
    edge01 := by
      dsimp [xf]
      cases h0 : x 0 <;> cases h1 : x 1 <;> simp_all
    edge12 := by
      dsimp [xf]
      cases h1 : x 1 <;> cases h2 : x 2 <;> simp_all
    edge20 := by
      dsimp [xf]
      cases h2 : x 2 <;> cases h0 : x 0 <;> simp_all
  }, ?_⟩
  simp only [xf, k3FractionalWeight, k3CoverWeight]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num

/-- Every fractional vertex cover of `K₃` has weight at least `3 / 2`. -/
theorem k3FractionalVertexCover_ge_three_halves (x : Fin 3 → ℝ)
    (h : IsK3FractionalVertexCover x) :
    (3 / 2 : ℝ) ≤ k3FractionalWeight x := by
  unfold k3FractionalWeight
  linarith [h.edge01, h.edge12, h.edge20]

/-- The uniform half-integral vector `x ≡ 1 / 2` is a feasible fractional vertex cover of `K₃`
attaining total weight `3 / 2`. -/
theorem k3FractionalVertexCover_half :
    IsK3FractionalVertexCover (fun _ => (1 / 2 : ℝ)) ∧
    k3FractionalWeight (fun _ => (1 / 2 : ℝ)) = 3 / 2 := by
  refine ⟨{
    nonneg := fun _ => by norm_num
    le_one := fun _ => by norm_num
    edge01 := by norm_num
    edge12 := by norm_num
    edge20 := by norm_num
  }, ?_⟩
  unfold k3FractionalWeight
  norm_num

/-- **Exact Fractional vs. Integral Vertex-Cover Gap on `K₃` (`k3VertexCoverFractionalGap`)**:
integral vertex cover optimum is `2`, fractional LP optimum is `3 / 2`, giving strict separation
`3 / 2 < 2` and exact integrality gap `4 / 3`. -/
theorem k3VertexCoverFractionalGap :
    ((∀ x, IsK3IntegralVertexCover x → 2 ≤ k3CoverWeight x) ∧
     (∃ x, IsK3IntegralVertexCover x ∧ k3CoverWeight x = 2)) ∧
    ((∀ x, IsK3FractionalVertexCover x → (3 / 2 : ℝ) ≤ k3FractionalWeight x) ∧
     (∃ x, IsK3FractionalVertexCover x ∧ k3FractionalWeight x = 3 / 2)) ∧
    ((3 / 2 : ℝ) < 2 ∧ (2 : ℝ) / (3 / 2) = 4 / 3) :=
  ⟨⟨k3IntegralVertexCover_ge_two, ⟨k3MinCoverWitness, k3MinCoverWitness_spec⟩⟩,
   ⟨k3FractionalVertexCover_ge_three_halves,
     ⟨fun _ => (1 / 2 : ℝ), k3FractionalVertexCover_half⟩⟩,
   by norm_num⟩

end K3VertexCover

/-! ## 3. Relaxation-Only Certificate `PrefixSplit` Wall on 4-Vertex Graphs -/

section RelaxationPrefixSplit

/-- A finite simple undirected graph on vertex set `Fin n`, specified by a symmetric, irreflexive
Boolean adjacency relation. -/
structure SimpleGraphN (n : ℕ) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  irrefl : ∀ v : Fin n, adj v v = false

/-- Canonical set of unordered edges `{u, v}` represented as ordered pairs `u < v`. -/
def undirectedEdges {n : ℕ} (G : SimpleGraphN n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun e => e.1 < e.2 ∧ G.adj e.1 e.2 = true)

/-- Number of undirected edges of `G`. -/
def edgeCount {n : ℕ} (G : SimpleGraphN n) : ℕ :=
  (undirectedEdges G).card

/-- Number of edges of `G` cut by a Boolean vertex assignment `x : Fin n → Bool`. -/
def cutVal {n : ℕ} (G : SimpleGraphN n) (x : Fin n → Bool) : ℕ :=
  ((undirectedEdges G).filter (fun e => x e.1 ≠ x e.2)).card

/-- Exact integral Max-Cut optimum on `G`, defined as the finite supremum over all Boolean
assignments `Fin n → Bool`. -/
def integralMaxCut {n : ℕ} (G : SimpleGraphN n) : ℕ :=
  Finset.univ.sup (cutVal G)

/-- A graph `G` is 2-colorable (bipartite) if some Boolean coloring separates every adjacent pair. -/
def IsTwoColorable {n : ℕ} (G : SimpleGraphN n) : Prop :=
  ∃ c : Fin n → Bool, ∀ u v : Fin n, G.adj u v = true → c u ≠ c v

/-- Full-cut satisfiability: the integral Max-Cut cuts every edge of `G`. -/
def HasFullIntegralCut {n : ℕ} (G : SimpleGraphN n) : Prop :=
  integralMaxCut G = edgeCount G

/-- Every Boolean cut cuts at most `edgeCount G` edges. -/
theorem cutVal_le_edgeCount {n : ℕ} (G : SimpleGraphN n) (x : Fin n → Bool) :
    cutVal G x ≤ edgeCount G :=
  Finset.card_filter_le _ _

/-- Every integral Max-Cut is at most `edgeCount G`. -/
theorem integralMaxCut_le_edgeCount {n : ℕ} (G : SimpleGraphN n) :
    integralMaxCut G ≤ edgeCount G :=
  Finset.sup_le fun x _ => cutVal_le_edgeCount G x

/-- **Characterization of 2-colorability via integral Max-Cut**: a finite simple graph `G` is
2-colorable if and only if its integral Max-Cut equals its total edge count. -/
theorem isTwoColorable_iff_fullCut {n : ℕ} (G : SimpleGraphN n) :
    IsTwoColorable G ↔ HasFullIntegralCut G := by
  constructor
  · rintro ⟨c, hc⟩
    have hEq : cutVal G c = edgeCount G := by
      unfold cutVal edgeCount
      congr 1
      apply Finset.filter_true_of_mem
      intro e he
      simp only [undirectedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact hc e.1 e.2 he.2
    exact le_antisymm (integralMaxCut_le_edgeCount G)
      (hEq ▸ Finset.le_sup (f := cutVal G) (Finset.mem_univ c))
  · intro hFull
    have hNonempty : (Finset.univ : Finset (Fin n → Bool)).Nonempty :=
      ⟨fun _ => false, Finset.mem_univ _⟩
    obtain ⟨c, _, hcSup⟩ := Finset.exists_mem_eq_sup Finset.univ hNonempty (cutVal G)
    have hcEq : cutVal G c = edgeCount G := hcSup.symm.trans hFull
    have hFiltEq :
        (undirectedEdges G).filter (fun e => c e.1 ≠ c e.2) = undirectedEdges G :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hcEq.symm)
    refine ⟨c, fun u v hAdj => ?_⟩
    have hNe : u ≠ v := by
      intro hEq
      subst hEq
      rw [G.irrefl] at hAdj
      exact Bool.noConfusion hAdj
    rcases lt_or_gt_of_ne hNe with hlt | hgt
    · have hMem : (u, v) ∈ undirectedEdges G := by
        simp [undirectedEdges, hlt, hAdj]
      rw [← hFiltEq, Finset.mem_filter] at hMem
      exact hMem.2
    · have hAdj' : G.adj v u = true := by
        rw [G.symm]
        exact hAdj
      have hMem : (v, u) ∈ undirectedEdges G := by
        simp [undirectedEdges, hgt, hAdj']
      rw [← hFiltEq, Finset.mem_filter] at hMem
      exact Ne.symm hMem.2

/-- Pairwise-marginal Max-Cut LP polytope on an arbitrary finite simple graph `G : SimpleGraphN n`. -/
structure IsGraphPairwiseCutLP {n : ℕ} (G : SimpleGraphN n)
    (p : Fin n → ℝ) (y : Fin n × Fin n → ℝ) : Prop where
  p_nonneg : ∀ i : Fin n, 0 ≤ p i
  p_le_one : ∀ i : Fin n, p i ≤ 1
  y_nonneg : ∀ e ∈ undirectedEdges G, 0 ≤ y e
  y_le_one : ∀ e ∈ undirectedEdges G, y e ≤ 1
  y_le_sum : ∀ e ∈ undirectedEdges G, y e ≤ p e.1 + p e.2
  y_le_sub : ∀ e ∈ undirectedEdges G, y e ≤ 2 - p e.1 - p e.2

/-- Objective value of a pairwise-marginal LP edge assignment `y` on `G`. -/
def graphPairwiseLPObj {n : ℕ} (G : SimpleGraphN n) (y : Fin n × Fin n → ℝ) : ℝ :=
  ∑ e ∈ undirectedEdges G, y e

/-- Exact pairwise-marginal LP optimum value on `G` (proved equal to the true maximum of
`graphPairwiseLPObj G` over `IsGraphPairwiseCutLP G` in `graphPairwiseLP_opt_eq_edgeCount`). -/
def lpOptVal {n : ℕ} (G : SimpleGraphN n) : ℝ :=
  (edgeCount G : ℝ)

/-- **Universal Collapse of the Pairwise-Marginal Cut LP**: on EVERY finite simple graph `G`,
every feasible pairwise-LP solution satisfies `graphPairwiseLPObj G y ≤ edgeCount G`, and the
half-integral assignment `p ≡ 1 / 2`, `y ≡ 1` is feasible and attains `edgeCount G` exactly.
Thus the pairwise-marginal LP optimum carries no information beyond edge cardinality. -/
theorem graphPairwiseLP_opt_eq_edgeCount {n : ℕ} (G : SimpleGraphN n) :
    (∀ p y, IsGraphPairwiseCutLP G p y → graphPairwiseLPObj G y ≤ lpOptVal G) ∧
    (∃ p y, IsGraphPairwiseCutLP G p y ∧ graphPairwiseLPObj G y = lpOptVal G) := by
  constructor
  · intro p y h
    unfold graphPairwiseLPObj lpOptVal edgeCount
    calc
      ∑ e ∈ undirectedEdges G, y e ≤ ∑ _e ∈ undirectedEdges G, (1 : ℝ) :=
        Finset.sum_le_sum fun e he => h.y_le_one e he
      _ = ((undirectedEdges G).card : ℝ) := by simp
  · refine ⟨fun _ => (1 / 2 : ℝ), fun _ => 1, ?_, ?_⟩
    · exact {
        p_nonneg := fun _ => by norm_num
        p_le_one := fun _ => by norm_num
        y_nonneg := fun _ _ => by norm_num
        y_le_one := fun _ _ => by norm_num
        y_le_sum := fun _ _ => by norm_num
        y_le_sub := fun _ _ => by norm_num
      }
    · simp [graphPairwiseLPObj, lpOptVal, edgeCount]

/-- 4-vertex non-bipartite witness `k3PlusIso`: triangle on `{0, 1, 2}` plus isolated vertex `3`. -/
def k3PlusIso : SimpleGraphN 4 where
  adj u v := decide (u ≠ v ∧ u.val < 3 ∧ v.val < 3)
  symm u v := by fin_cases u <;> fin_cases v <;> decide
  irrefl v := by fin_cases v <;> decide

/-- 4-vertex bipartite witness `path4Graph`: simple path `0 - 1 - 2 - 3`. -/
def path4Graph : SimpleGraphN 4 where
  adj u v := decide (u.val + 1 = v.val ∨ v.val + 1 = u.val)
  symm u v := by fin_cases u <;> fin_cases v <;> decide
  irrefl v := by fin_cases v <;> decide

/-- Explicit edge set of `k3PlusIso`: `{(0, 1), (0, 2), (1, 2)}`. -/
theorem undirectedEdges_k3PlusIso :
    undirectedEdges k3PlusIso = {(0, 1), (0, 2), (1, 2)} := by
  decide

/-- Explicit edge set of `path4Graph`: `{(0, 1), (1, 2), (2, 3)}`. -/
theorem undirectedEdges_path4Graph :
    undirectedEdges path4Graph = {(0, 1), (1, 2), (2, 3)} := by
  decide

/-- Both 4-vertex witnesses have exactly `3` edges. -/
theorem edgeCount_k3PlusIso : edgeCount k3PlusIso = 3 := by
  decide

theorem edgeCount_path4Graph : edgeCount path4Graph = 3 := by
  decide

/-- Every Boolean assignment cuts at most `2` edges of `k3PlusIso`. -/
theorem cutVal_k3PlusIso_le_two (x : Fin 4 → Bool) : cutVal k3PlusIso x ≤ 2 := by
  unfold cutVal
  rw [undirectedEdges_k3PlusIso]
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    simp [Finset.filter_insert, Finset.filter_singleton, h0, h1, h2]

/-- Integral Max-Cut of `k3PlusIso` equals `2`. -/
theorem integralMaxCut_k3PlusIso : integralMaxCut k3PlusIso = 2 := by
  have hWit : cutVal k3PlusIso ![true, true, false, false] = 2 := by decide
  exact le_antisymm
    (Finset.sup_le fun x _ => cutVal_k3PlusIso_le_two x)
    (hWit ▸ Finset.le_sup (f := cutVal k3PlusIso) (Finset.mem_univ _))

/-- Integral Max-Cut of `path4Graph` equals `3`. -/
theorem integralMaxCut_path4Graph : integralMaxCut path4Graph = 3 := by
  have hWit : cutVal path4Graph ![false, true, false, true] = 3 := by decide
  have hLe : integralMaxCut path4Graph ≤ 3 :=
    edgeCount_path4Graph ▸ integralMaxCut_le_edgeCount path4Graph
  exact le_antisymm hLe
    (hWit ▸ Finset.le_sup (f := cutVal path4Graph) (Finset.mem_univ _))

/-- `path4Graph` is 2-colorable (and full-cut satisfiable). -/
theorem path4Graph_twoColorable : IsTwoColorable path4Graph :=
  (isTwoColorable_iff_fullCut path4Graph).mpr (by
    unfold HasFullIntegralCut
    rw [integralMaxCut_path4Graph, edgeCount_path4Graph])

/-- `k3PlusIso` is NOT 2-colorable (its integral Max-Cut `2` falls short of edge count `3`). -/
theorem k3PlusIso_not_twoColorable : ¬ IsTwoColorable k3PlusIso := by
  rw [isTwoColorable_iff_fullCut]
  unfold HasFullIntegralCut
  rw [integralMaxCut_k3PlusIso, edgeCount_k3PlusIso]
  omega

/-- Admitted class of 3-edge simple graphs on `Fin 4`. -/
def ThreeEdgeGraphs4 (G : SimpleGraphN 4) : Prop :=
  edgeCount G = 3

/-- Relaxation-only readout prefix recording `(edgeCount G, lpOptVal G)`. -/
def lpSummaryPrefix (_T : ℕ) (G : SimpleGraphN 4) : ℕ × ℝ :=
  (edgeCount G, lpOptVal G)

/-- Integral Max-Cut readout prefix recording `(edgeCount G, integralMaxCut G)`. -/
def integralMaxCutPrefix (_T : ℕ) (G : SimpleGraphN 4) : ℕ × ℕ :=
  (edgeCount G, integralMaxCut G)

/-- `path4Graph` and `k3PlusIso` produce identical edge counts (`3`) and identical pairwise-LP
optima (`3`), hence identical `lpSummaryPrefix` readouts at every horizon `T`. -/
theorem lpSummaryPrefix_agree (T : ℕ) :
    lpSummaryPrefix T path4Graph = lpSummaryPrefix T k3PlusIso := by
  simp [lpSummaryPrefix, lpOptVal, edgeCount_path4Graph, edgeCount_k3PlusIso]

/-- **Relaxation-Only Certificate `PrefixSplit` Wall (`lpRelaxationValuePrefixSplit`)**:
on the admitted class `ThreeEdgeGraphs4` of 3-edge graphs on `Fin 4`, `path4Graph` (2-colorable,
integral Max-Cut `3`) and `k3PlusIso` (non-2-colorable, integral Max-Cut `2`) share identical edge
count (`3`) and identical pairwise-LP optimum (`3`) at every horizon `T`. Consequently:
1. `lpSummaryPrefix` suffers an exact `FiniteLog.PrefixSplit` for both `IsTwoColorable` and
   `HasFullIntegralCut` at every horizon `T`,
2. Every `FiniteLog.SoundAlarm` reading only `lpSummaryPrefix` stays silent on `k3PlusIso`,
3. No `FiniteLog.ExactPrefixCert` exists for `IsTwoColorable` or `HasFullIntegralCut` from
   `lpSummaryPrefix`, and
4. By contrast, `integralMaxCutPrefix` strictly separates `path4Graph` (`3`) from `k3PlusIso` (`2`)
   and provides an `ExactPrefixCert` for `IsTwoColorable` across all `SimpleGraphN 4`. -/
theorem lpRelaxationValuePrefixSplit (T : ℕ) :
    (edgeCount path4Graph = 3 ∧ edgeCount k3PlusIso = 3) ∧
    (lpOptVal path4Graph = 3 ∧ lpOptVal k3PlusIso = 3) ∧
    (integralMaxCut path4Graph = 3 ∧ integralMaxCut k3PlusIso = 2) ∧
    PrefixSplit lpSummaryPrefix ThreeEdgeGraphs4 IsTwoColorable T ∧
    PrefixSplit lpSummaryPrefix ThreeEdgeGraphs4 HasFullIntegralCut T ∧
    (∀ alarm : (ℕ × ℝ) → Bool,
      SoundAlarm lpSummaryPrefix ThreeEdgeGraphs4 IsTwoColorable T alarm →
      alarm (lpSummaryPrefix T k3PlusIso) = false) ∧
    ¬ ExactPrefixCert lpSummaryPrefix ThreeEdgeGraphs4 IsTwoColorable T ∧
    ¬ ExactPrefixCert lpSummaryPrefix ThreeEdgeGraphs4 HasFullIntegralCut T ∧
    integralMaxCutPrefix T k3PlusIso ≠ integralMaxCutPrefix T path4Graph ∧
    ExactPrefixCert integralMaxCutPrefix (fun _ => True) IsTwoColorable T := by
  have hSplitColor : PrefixSplit lpSummaryPrefix ThreeEdgeGraphs4 IsTwoColorable T :=
    ⟨path4Graph, k3PlusIso, edgeCount_path4Graph, edgeCount_k3PlusIso,
      lpSummaryPrefix_agree T, path4Graph_twoColorable, k3PlusIso_not_twoColorable⟩
  have hFullPath : HasFullIntegralCut path4Graph :=
    (isTwoColorable_iff_fullCut path4Graph).mp path4Graph_twoColorable
  have hNotFullK3 : ¬ HasFullIntegralCut k3PlusIso := fun h =>
    k3PlusIso_not_twoColorable ((isTwoColorable_iff_fullCut k3PlusIso).mpr h)
  have hSplitFull : PrefixSplit lpSummaryPrefix ThreeEdgeGraphs4 HasFullIntegralCut T :=
    ⟨path4Graph, k3PlusIso, edgeCount_path4Graph, edgeCount_k3PlusIso,
      lpSummaryPrefix_agree T, hFullPath, hNotFullK3⟩
  refine ⟨⟨edgeCount_path4Graph, edgeCount_k3PlusIso⟩,
    ⟨by simp [lpOptVal, edgeCount_path4Graph], by simp [lpOptVal, edgeCount_k3PlusIso]⟩,
    ⟨integralMaxCut_path4Graph, integralMaxCut_k3PlusIso⟩,
    hSplitColor, hSplitFull, ?_, ?_, ?_, ?_, ?_⟩
  · intro alarm hSound
    exact soundAlarmPassesMate (D := ThreeEdgeGraphs4) edgeCount_path4Graph path4Graph_twoColorable
      (lpSummaryPrefix_agree T) alarm hSound
  · exact splitRefutesExactCert hSplitColor
  · exact splitRefutesExactCert hSplitFull
  · intro hEq
    have hCutEq : integralMaxCut k3PlusIso = integralMaxCut path4Graph :=
      congrArg Prod.snd hEq
    rw [integralMaxCut_k3PlusIso, integralMaxCut_path4Graph] at hCutEq
    omega
  · refine ⟨fun q => q.2 = q.1, fun G _ => ?_⟩
    exact isTwoColorable_iff_fullCut G

end RelaxationPrefixSplit

/-! ## 4. Concrete `独 ⊭`: Relaxation Hierarchy Law Does Not Entail Solver Stance -/

section ConcreteParamIndep

/-- Descriptive three-level relaxation hierarchy law on a triple `(intOpt, sdpOpt, lpOpt)` for
`K₃`: `intOpt` is the exact integral Max-Cut optimum, `sdpOpt` is the exact unit-vector SDP optimum
across all dimensions, `lpOpt` is the exact pairwise-marginal LP optimum, and
`(intOpt : ℝ) < sdpOpt < lpOpt`. -/
def K3MaxCutHierarchyLaw (v : ℕ × ℝ × ℝ) : Prop :=
  ((∀ x : Fin 3 → Bool, k3CutVal x ≤ v.1) ∧ (∃ x : Fin 3 → Bool, k3CutVal x = v.1)) ∧
  ((∀ (d : ℕ) (u : Fin 3 → Fin d → ℝ), (∀ i, eucSqNorm (u i) = 1) → k3SdpVal u ≤ v.2.1) ∧
   (∃ (d : ℕ) (u : Fin 3 → Fin d → ℝ),
     (∀ i, eucSqNorm (u i) = 1) ∧ k3SdpVal u = v.2.1)) ∧
  ((∀ p y01 y12 y20, IsPairwiseCutLP p y01 y12 y20 → y01 + y12 + y20 ≤ v.2.2) ∧
   (∃ p y01 y12 y20, IsPairwiseCutLP p y01 y12 y20 ∧ y01 + y12 + y20 = v.2.2)) ∧
  (v.1 : ℝ) < v.2.1 ∧ v.2.1 < v.2.2

/-- The exact optimum triple `(2, 9 / 4, 3)` realized on `K₃`. -/
noncomputable def k3OptTriple : ℕ × ℝ × ℝ := (2, 9 / 4, 3)

/-- `k3OptTriple` satisfies `K3MaxCutHierarchyLaw`, directly from `k3MaxCutThreeTierGap`. -/
theorem k3OptTriple_satisfies_law : K3MaxCutHierarchyLaw k3OptTriple := by
  rcases k3MaxCutThreeTierGap with ⟨hInt, hSdp, hLp, hLt1, hLt2, _, _⟩
  exact ⟨hInt, hSdp, hLp, hLt1, hLt2⟩

/-- Concrete `K₃` three-level relaxation law paired with a `Bool` solver stance
(`true` = adopt fast convex relaxation bound, `false` = require exact integral optimization). -/
def k3RelaxationStanceLaw (v : ℕ × ℝ × ℝ) (_ : Bool) : Prop :=
  K3MaxCutHierarchyLaw v

/-- **Concrete `独 ⊭` Non-Entailment (`relaxationGapNormativeUnderdetermined`)**:
the descriptive `K₃` three-level relaxation law `k3RelaxationStanceLaw` satisfies
`Boundaries.ParamIndep` over opposing fast-relaxation (`true`) vs. exact-integral (`false`)
stances, is concretely witnessed at `k3OptTriple` for both stances, entails neither stance alone,
and refutes any sound-and-complete closed certificate for any splitting stance target. -/
theorem relaxationGapNormativeUnderdetermined :
    ParamIndep k3RelaxationStanceLaw ∧
    k3RelaxationStanceLaw k3OptTriple true ∧
    k3RelaxationStanceLaw k3OptTriple false ∧
    ¬ (∀ v b, k3RelaxationStanceLaw v b → b = true) ∧
    ¬ (∀ v b, k3RelaxationStanceLaw v b → b = false) ∧
    (∀ Target : Bool → Prop, Target true → ¬ Target false →
      ((∀ p : (ℕ × ℝ × ℝ) × Bool, k3RelaxationStanceLaw p.1 p.2 → Target p.2) →
        ¬ k3RelaxationStanceLaw k3OptTriple true) ∧
      ((∀ p : (ℕ × ℝ × ℝ) × Bool, Target p.2 → k3RelaxationStanceLaw p.1 p.2) →
        k3RelaxationStanceLaw k3OptTriple false) ∧
      ¬ ((∀ p : (ℕ × ℝ × ℝ) × Bool, Target p.2 → k3RelaxationStanceLaw p.1 p.2) ∧
         (∀ p : (ℕ × ℝ × ℝ) × Bool, k3RelaxationStanceLaw p.1 p.2 → Target p.2))) := by
  have hIndep : ParamIndep k3RelaxationStanceLaw :=
    paramIndepOfDynamics K3MaxCutHierarchyLaw
  have hTrue : k3RelaxationStanceLaw k3OptTriple true := k3OptTriple_satisfies_law
  have hFalse : k3RelaxationStanceLaw k3OptTriple false := k3OptTriple_satisfies_law
  have hNotTrue : ¬ (∀ v b, k3RelaxationStanceLaw v b → b = true) :=
    hIndep.cannotEntail (Target := fun b => b = true) hTrue (v₀ := false) Bool.noConfusion
  have hNotFalse : ¬ (∀ v b, k3RelaxationStanceLaw v b → b = false) :=
    hIndep.cannotEntail (Target := fun b => b = false) hFalse (v₀ := true) Bool.noConfusion
  refine ⟨hIndep, hTrue, hFalse, hNotTrue, hNotFalse, ?_⟩
  intro Target hYes hNo
  exact paramIndepRefutesClosedCert hIndep (d := k3OptTriple) hYes hNo

end ConcreteParamIndep

end Dao.Analysis.Geometry.RelaxationIntegralityGap
