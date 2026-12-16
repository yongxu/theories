import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import OperationalSpace.Base
import OperationalSpace.Classicality
import OperationalSpace.SimplexBase

/-!
# Core Kernel II — Dimension-Free Base-Seminorm DPI & Infinite-Dimensional `ℓ¹(ℕ)` (`OperationalSpace.InfiniteDim`)

Promoted from `OpenFrontier/InfiniteDimAndRecovery.lean` §1–2 into `OperationalSpace` (`Layer 0c`),
with zero upward imports into `ProbabilityCore`, `ObservationalChannels`, `QuantumOperatorLayer`,
or `L1-L3-constructive`:
1. Dimension-free `PositiveContractiveMap`, `OrderUnitElement`, dual order-unit contraction DPI,
   and `general_baseSeminorm_dpi` / `general_baseDist_dpi` (zero `[Fintype]` hypothesis).
2. Concrete infinite-dimensional `ℓ¹(ℕ)` operational space `l1BaseNormSpace` (`L1Seq := ℓ¹(ℕ, ℝ)`),
   `l1BaseNormSpace_infinite_dim`, `geometricState`, `NatMarkovKernel`, and
   `l1_nat_infinite_dim_operational_dpi`.
-/

namespace OperationalSpace.InfiniteDim

open scoped BigOperators ENNReal NNReal
open OperationalSpace
open OperationalSpace.SimplexBase

universe u v w

/-! ## Section 1: Dimension-Free Base-Seminorm DPI & Dual Order-Unit Contraction (No `[Fintype]`) -/

/-- Positive trace-nonincreasing (sub-unital) linear map between arbitrary
`BaseNormSpace`s, with no `[Fintype]` or finite-dimensionality assumption. -/
structure PositiveContractiveMap {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    (B₁ : BaseNormSpace V₁) (B₂ : BaseNormSpace V₂) where
  map : V₁ →ₗ[ℝ] V₂
  maps_cone : ∀ {x : V₁}, B₁.cone x → B₂.cone (map x)
  trace_le : ∀ {x : V₁}, B₁.cone x → B₂.trace (map x) ≤ B₁.trace x

/-- Identity positive contractive map. -/
def PositiveContractiveMap.id {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) : PositiveContractiveMap B B where
  map := LinearMap.id
  maps_cone := fun h => h
  trace_le := fun _ => le_rfl

/-- Sequential composition of positive contractive maps. -/
def PositiveContractiveMap.comp {V₁ : Type u} {V₂ : Type v} {V₃ : Type w}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup V₃] [Module ℝ V₃]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂} {B₃ : BaseNormSpace V₃}
    (Ψ : PositiveContractiveMap B₂ B₃) (Φ : PositiveContractiveMap B₁ B₂) :
    PositiveContractiveMap B₁ B₃ where
  map := Ψ.map.comp Φ.map
  maps_cone := fun h => Ψ.maps_cone (Φ.maps_cone h)
  trace_le := fun h => (Ψ.trace_le (Φ.maps_cone h)).trans (Φ.trace_le h)

/-- Every trace-preserving `PositiveUnitMap` is a `PositiveContractiveMap`. -/
def PositiveUnitMap.toPositiveContractiveMap {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : PositiveUnitMap B₁ B₂) : PositiveContractiveMap B₁ B₂ where
  map := Φ.map
  maps_cone := Φ.maps_cone
  trace_le := fun {x} _ => le_of_eq (Φ.preserves_trace x)

/-- **Dimension-Free Base-Seminorm DPI (`general_baseSeminorm_dpi`):**
Every positive trace-nonincreasing linear map between arbitrary (possibly infinite-dimensional)
`BaseNormSpace`s contracts the intrinsic split base seminorm, with zero `[Fintype]` hypothesis. -/
theorem general_baseSeminorm_dpi {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : PositiveContractiveMap B₁ B₂) (x : V₁) :
    B₂.baseSeminorm (Φ.map x) ≤ B₁.baseSeminorm x := by
  refine B₁.le_baseSeminorm fun p q hp hq hEq => ?_
  have hmap : Φ.map x = Φ.map p - Φ.map q := by rw [hEq, map_sub]
  have hle := B₂.baseSeminorm_le_of_split (Φ.maps_cone hp) (Φ.maps_cone hq) hmap
  exact hle.trans (add_le_add (Φ.trace_le hp) (Φ.trace_le hq))

/-- **Dimension-Free Base-Distance DPI (`general_baseDist_dpi`):**
Every positive trace-nonincreasing linear map contracts `baseDist` across arbitrary carriers. -/
theorem general_baseDist_dpi {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : PositiveContractiveMap B₁ B₂) (x y : V₁) :
    B₂.baseDist (Φ.map x) (Φ.map y) ≤ B₁.baseDist x y := by
  unfold BaseNormSpace.baseDist
  rw [← map_sub]
  exact mul_le_mul_of_nonneg_left (general_baseSeminorm_dpi Φ (x - y)) (by norm_num)

/-- Element of the dual order-unit space of a `BaseNormSpace`: a linear functional `form : V →ₗ[ℝ] ℝ`
uniformly dominated by a nonnegative multiple of `B.trace` on the positive cone `B.cone`. -/
structure OrderUnitElement {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) where
  form : V →ₗ[ℝ] ℝ
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  abs_le_bound : ∀ {x : V}, B.cone x → |form x| ≤ bound * B.trace x

/-- Embed any `OperationalSpace.Effect B` into the dual order-unit space with bound `1`. -/
def OrderUnitElement.ofEffect {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (e : Effect B) : OrderUnitElement B where
  form := e.form
  bound := 1
  bound_nonneg := zero_le_one
  abs_le_bound := fun {x} hx => by
    rw [one_mul, abs_of_nonneg (e.nonneg_on_pos hx)]
    exact e.le_unit_on_pos hx

/-- Set of nonnegative order-unit dominance constants `c` for `a : OrderUnitElement B`. -/
def OrderUnitElement.normSet {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (a : OrderUnitElement B) : Set ℝ :=
  { c : ℝ | 0 ≤ c ∧ ∀ {x : V}, B.cone x → |a.form x| ≤ c * B.trace x }

/-- Intrinsic dual order-unit norm `‖a‖_u := sInf { c ≥ 0 | ∀ x ∈ cone, |a(x)| ≤ c * trace(x) }`. -/
noncomputable def OrderUnitElement.orderUnitNorm {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (a : OrderUnitElement B) : ℝ :=
  sInf a.normSet

theorem OrderUnitElement.normSet_nonempty {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (a : OrderUnitElement B) : a.normSet.Nonempty :=
  ⟨a.bound, a.bound_nonneg, a.abs_le_bound⟩

theorem OrderUnitElement.normSet_bddBelow {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (a : OrderUnitElement B) : BddBelow a.normSet :=
  ⟨0, fun _ hc => hc.1⟩

theorem OrderUnitElement.orderUnitNorm_nonneg {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (a : OrderUnitElement B) : 0 ≤ a.orderUnitNorm :=
  le_csInf a.normSet_nonempty fun _ hc => hc.1

theorem OrderUnitElement.orderUnitNorm_le {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (a : OrderUnitElement B) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ {x : V}, B.cone x → |a.form x| ≤ c * B.trace x) :
    a.orderUnitNorm ≤ c :=
  csInf_le a.normSet_bddBelow ⟨hc0, hc⟩

theorem OrderUnitElement.abs_eval_le_orderUnitNorm_trace {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (a : OrderUnitElement B) {x : V} (hx : B.cone x) :
    |a.form x| ≤ a.orderUnitNorm * B.trace x := by
  rcases eq_or_lt_of_le (B.trace_nonneg hx) with hu0 | huPos
  · have hbound : |a.form x| ≤ 0 := by
      have h := a.abs_le_bound hx
      rwa [← hu0, mul_zero] at h
    have hzero : |a.form x| = 0 := le_antisymm hbound (abs_nonneg _)
    rw [hzero, ← hu0, mul_zero]
  · have hdiv : |a.form x| / B.trace x ≤ a.orderUnitNorm := by
      refine le_csInf a.normSet_nonempty fun c hc => ?_
      exact (div_le_iff₀ huPos).mpr (hc.2 hx)
    exact (div_le_iff₀ huPos).mp hdiv

/-- **Dual Pairing Inequality (`abs_eval_le_orderUnitNorm_baseSeminorm`):**
For any vector `x : V` in an arbitrary `BaseNormSpace V`, `|a(x)| ≤ ‖a‖_u * baseSeminorm x`. -/
theorem abs_eval_le_orderUnitNorm_baseSeminorm {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (a : OrderUnitElement B) (x : V) :
    |a.form x| ≤ a.orderUnitNorm * B.baseSeminorm x := by
  have hun : 0 ≤ a.orderUnitNorm := a.orderUnitNorm_nonneg
  rcases eq_or_lt_of_le hun with hu0 | huPos
  · have hzero : |a.form x| = 0 := by
      obtain ⟨p, q, hp, hq, hEq⟩ := B.generating x
      have hp0 : |a.form p| ≤ 0 := by
        simpa [← hu0] using a.abs_eval_le_orderUnitNorm_trace hp
      have hq0 : |a.form q| ≤ 0 := by
        simpa [← hu0] using a.abs_eval_le_orderUnitNorm_trace hq
      have hsub : a.form x = a.form p - a.form q := by rw [hEq, map_sub]
      rw [hsub]
      exact le_antisymm ((abs_sub _ _).trans (by linarith)) (abs_nonneg _)
    rw [hzero, ← hu0, zero_mul]
  · have hdiv : |a.form x| / a.orderUnitNorm ≤ B.baseSeminorm x := by
      refine B.le_baseSeminorm fun p q hp hq hEq => ?_
      rw [div_le_iff₀ huPos]
      have hp_le := a.abs_eval_le_orderUnitNorm_trace hp
      have hq_le := a.abs_eval_le_orderUnitNorm_trace hq
      have hsub : a.form x = a.form p - a.form q := by rw [hEq, map_sub]
      rw [hsub]
      calc
        |a.form p - a.form q| ≤ |a.form p| + |a.form q| := abs_sub _ _
        _ ≤ a.orderUnitNorm * B.trace p + a.orderUnitNorm * B.trace q := add_le_add hp_le hq_le
        _ = (B.trace p + B.trace q) * a.orderUnitNorm := by ring
    exact ((div_le_iff₀ huPos).mp hdiv).trans_eq (mul_comm _ _)

/-- Heisenberg-picture pullback of a dual `OrderUnitElement` along a `PositiveContractiveMap`. -/
def OrderUnitElement.pullback {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : PositiveContractiveMap B₁ B₂) (a : OrderUnitElement B₂) : OrderUnitElement B₁ where
  form := a.form.comp Φ.map
  bound := a.bound
  bound_nonneg := a.bound_nonneg
  abs_le_bound := fun {x} hx => by
    change |a.form (Φ.map x)| ≤ a.bound * B₁.trace x
    exact (a.abs_le_bound (Φ.maps_cone hx)).trans
      (mul_le_mul_of_nonneg_left (Φ.trace_le hx) a.bound_nonneg)

/-- **Dual Order-Unit Contraction DPI (`dual_orderUnit_contraction_dpi`):**
Pulling back a dual order-unit functional along any `PositiveContractiveMap` between arbitrary
(possibly infinite-dimensional) `BaseNormSpace`s is non-expansive in `orderUnitNorm`. -/
theorem dual_orderUnit_contraction_dpi {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : PositiveContractiveMap B₁ B₂) (a : OrderUnitElement B₂) :
    (a.pullback Φ).orderUnitNorm ≤ a.orderUnitNorm := by
  refine (a.pullback Φ).orderUnitNorm_le a.orderUnitNorm_nonneg fun {x} hx => ?_
  change |a.form (Φ.map x)| ≤ a.orderUnitNorm * B₁.trace x
  exact (a.abs_eval_le_orderUnitNorm_trace (Φ.maps_cone hx)).trans
    (mul_le_mul_of_nonneg_left (Φ.trace_le hx) a.orderUnitNorm_nonneg)

/-- Dual difference bound under pullback: `|a(Φ x) - a(Φ y)| ≤ 2 * ‖a‖_u * baseDist x y`. -/
theorem abs_pullback_diff_le_baseDist {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : PositiveContractiveMap B₁ B₂) (a : OrderUnitElement B₂) (x y : V₁) :
    |a.form (Φ.map x) - a.form (Φ.map y)| ≤ 2 * a.orderUnitNorm * B₁.baseDist x y := by
  have hsub : a.form (Φ.map x) - a.form (Φ.map y) = (a.pullback Φ).form (x - y) := by
    simp [OrderUnitElement.pullback, map_sub]
  rw [hsub]
  have h1 := abs_eval_le_orderUnitNorm_baseSeminorm (a.pullback Φ) (x - y)
  have h2 := mul_le_mul_of_nonneg_right (dual_orderUnit_contraction_dpi Φ a) (B₁.baseSeminorm_nonneg (x - y))
  have hbd : B₁.baseSeminorm (x - y) = 2 * B₁.baseDist x y := by
    unfold BaseNormSpace.baseDist
    ring
  calc
    |(a.pullback Φ).form (x - y)| ≤ (a.pullback Φ).orderUnitNorm * B₁.baseSeminorm (x - y) := h1
    _ ≤ a.orderUnitNorm * B₁.baseSeminorm (x - y) := h2
    _ = 2 * a.orderUnitNorm * B₁.baseDist x y := by rw [hbd]; ring

/-- Order-unit identity element `u := B.trace` in the dual order-unit space. -/
def OrderUnitElement.unit {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) : OrderUnitElement B where
  form := B.trace
  bound := 1
  bound_nonneg := zero_le_one
  abs_le_bound := fun {x} hx => by
    rw [one_mul, abs_of_nonneg (B.trace_nonneg hx)]

/-- Embed any `B.IsAbstractEffect` linear functional into `OrderUnitElement B` with bound `1`. -/
def OrderUnitElement.ofAbstractEffect {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (e : V →ₗ[ℝ] ℝ) (he : B.IsAbstractEffect e) :
    OrderUnitElement B where
  form := e
  bound := 1
  bound_nonneg := zero_le_one
  abs_le_bound := fun {x} hx => by
    rw [one_mul, abs_of_nonneg (he x hx).1]
    exact (he x hx).2

/-- **Order-Unit Helstrom Attainment Corollary (`exists_orderUnitEffect_attaining_baseSeminorm`):**
Packages the Hahn–Banach attaining abstract effect from `OperationalSpace.Base` as an
`e : OrderUnitElement B` with `e.orderUnitNorm ≤ 1`, `B.IsAbstractEffect e.form`, and
`|((2 : ℝ) • e.form - u.form) x₀| = B.baseSeminorm x₀` (where `u := OrderUnitElement.unit B`). -/
theorem exists_orderUnitEffect_attaining_baseSeminorm {V : Type u}
    [AddCommGroup V] [Module ℝ V] (B : BaseNormSpace V) (x₀ : V) :
    ∃ e : OrderUnitElement B,
      e.orderUnitNorm ≤ 1 ∧
      B.IsAbstractEffect e.form ∧
      |((2 : ℝ) • e.form - (OrderUnitElement.unit B).form) x₀| = B.baseSeminorm x₀ := by
  obtain ⟨e₀, he₀, hAtt⟩ := exists_abstractEffect_attaining_baseSeminorm B x₀
  let e : OrderUnitElement B := OrderUnitElement.ofAbstractEffect e₀ he₀
  refine ⟨e, e.orderUnitNorm_le zero_le_one e.abs_le_bound, he₀, ?_⟩
  simpa [e, OrderUnitElement.ofAbstractEffect, OrderUnitElement.unit] using hAtt

/-- **Order-Unit Dual Norm Attainment (`exists_orderUnit_attaining_baseSeminorm`):**
Shows that the dual pairing inequality `abs_eval_le_orderUnitNorm_baseSeminorm` is sharp at every
vector `x₀ : V`: there exists `a : OrderUnitElement B` with `a.orderUnitNorm ≤ 1` and
`a.form x₀ = B.baseSeminorm x₀`. -/
theorem exists_orderUnit_attaining_baseSeminorm {V : Type u}
    [AddCommGroup V] [Module ℝ V] (B : BaseNormSpace V) (x₀ : V) :
    ∃ a : OrderUnitElement B,
      a.orderUnitNorm ≤ 1 ∧
      a.form x₀ = B.baseSeminorm x₀ := by
  obtain ⟨φ, hφ_x₀, hφ_le⟩ := B.exists_unit_dual_attaining_baseSeminorm x₀
  let a : OrderUnitElement B :=
    { form := φ
      bound := 1
      bound_nonneg := zero_le_one
      abs_le_bound := fun {x} hx => by
        rw [one_mul, ← B.baseSeminorm_of_cone hx]
        exact hφ_le x }
  exact ⟨a, a.orderUnitNorm_le zero_le_one a.abs_le_bound, hφ_x₀⟩

/-! ## Section 2: Concrete Infinite-Dimensional `ℓ¹(ℕ)` Operational Space & Markov DPI -/

/-- Summable real sequence space `ℓ¹(ℕ, ℝ)` via Mathlib's `lp` (all `f : ℕ → ℝ` with
`Summable (fun n => |f n|)`, NOT finite-support-only). -/
abbrev L1Seq : Type := lp (fun _ : ℕ => ℝ) (1 : ℝ≥0∞)

/-- Membership in `L1Seq` is exact summability of `|f n|`. -/
theorem l1Seq_mem_iff_summable_abs (f : ℕ → ℝ) :
    Memℓp f (1 : ℝ≥0∞) ↔ Summable (fun n : ℕ => |f n|) := by
  rw [memℓp_gen_iff (by norm_num)]
  simp [Real.norm_eq_abs]

/-- Every element of `L1Seq` has summable absolute values. -/
theorem l1Seq_summable_abs (f : L1Seq) : Summable (fun n : ℕ => |f n|) :=
  (l1Seq_mem_iff_summable_abs (f : ℕ → ℝ)).mp f.2

/-- Every element of `L1Seq` is itself summable. -/
theorem l1Seq_summable (f : L1Seq) : Summable (fun n : ℕ => f n) :=
  Summable.of_norm (by simpa [Real.norm_eq_abs] using l1Seq_summable_abs f)

/-- Positive part `max (f n) 0` belongs to `L1Seq`. -/
noncomputable def l1PosPart (f : L1Seq) : L1Seq :=
  ⟨fun n => max (f n) 0, (l1Seq_mem_iff_summable_abs _).mpr <| by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) (l1Seq_summable_abs f)
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)⟩

/-- Negative part `max (-f n) 0` belongs to `L1Seq`. -/
noncomputable def l1NegPart (f : L1Seq) : L1Seq :=
  ⟨fun n => max (-f n) 0, (l1Seq_mem_iff_summable_abs _).mpr <| by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) (l1Seq_summable_abs f)
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _)⟩

/-- Summation trace functional `f ↦ ∑' n : ℕ, f n` on `ℓ¹(ℕ)`. -/
noncomputable def l1Unit : L1Seq →ₗ[ℝ] ℝ where
  toFun f := ∑' n : ℕ, f n
  map_add' f g := Summable.tsum_add (l1Seq_summable f) (l1Seq_summable g)
  map_smul' _ _ := tsum_mul_left

theorem l1Unit_apply (f : L1Seq) : l1Unit f = ∑' n : ℕ, f n :=
  rfl

/-- **Infinite-Dimensional Operational Space `l1StateSpace` (`l1BaseNormSpace`):**
`BaseNormSpace L1Seq` over all summable real sequences on `ℕ`, with positive cone
`∀ n, 0 ≤ f n` and summation trace `∑' n, f n`. -/
noncomputable def l1BaseNormSpace : BaseNormSpace L1Seq where
  cone f := ∀ n : ℕ, 0 ≤ f n
  cone_zero _ := le_rfl
  cone_add hf hg n := add_nonneg (hf n) (hg n)
  cone_smul hc hf n := mul_nonneg hc (hf n)
  generating f := by
    refine ⟨l1PosPart f, l1NegPart f, fun _ => le_max_right _ _, fun _ => le_max_right _ _, ?_⟩
    ext n
    exact real_eq_pos_sub_neg (f n)
  trace := l1Unit
  trace_nonneg hf := tsum_nonneg hf

/-- Alias emphasizing the full `ℓ¹(ℕ)` state space carrier. -/
noncomputable abbrev l1StateSpace : BaseNormSpace L1Seq := l1BaseNormSpace

/-- **Exact `ℓ¹(ℕ)` Base-Seminorm Characterization (`l1_baseSeminorm_eq_tsum`):**
On `l1BaseNormSpace`, the intrinsic split base seminorm equals `∑' n : ℕ, |f n|`. -/
theorem l1_baseSeminorm_eq_tsum (f : L1Seq) :
    l1BaseNormSpace.baseSeminorm f = ∑' n : ℕ, |f n| := by
  apply le_antisymm
  · have hp : l1BaseNormSpace.cone (l1PosPart f) := fun _ => le_max_right _ _
    have hq : l1BaseNormSpace.cone (l1NegPart f) := fun _ => le_max_right _ _
    have hEq : f = l1PosPart f - l1NegPart f := by
      ext n
      exact real_eq_pos_sub_neg (f n)
    have hle := l1BaseNormSpace.baseSeminorm_le_of_split hp hq hEq
    have hsum : l1BaseNormSpace.trace (l1PosPart f) + l1BaseNormSpace.trace (l1NegPart f) =
        ∑' n : ℕ, |f n| := by
      change (∑' n : ℕ, (l1PosPart f) n) + (∑' n : ℕ, (l1NegPart f) n) = ∑' n : ℕ, |f n|
      rw [← Summable.tsum_add (l1Seq_summable (l1PosPart f)) (l1Seq_summable (l1NegPart f))]
      refine tsum_congr fun n => ?_
      exact (abs_eq_pos_add_neg (f n)).symm
    rwa [hsum] at hle
  · refine l1BaseNormSpace.le_baseSeminorm fun p q hp hq hEq => ?_
    change ∑' n : ℕ, |f n| ≤ (∑' n : ℕ, p n) + (∑' n : ℕ, q n)
    rw [← Summable.tsum_add (l1Seq_summable p) (l1Seq_summable q)]
    refine Summable.tsum_le_tsum (fun n => ?_) (l1Seq_summable_abs f)
      ((l1Seq_summable p).add (l1Seq_summable q))
    have hn : f n = p n - q n := congrArg (fun g : L1Seq => g n) hEq
    rw [hn]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hp n), abs_of_nonneg (hq n)])

/-- Exact identification with Mathlib's `lp` norm: `l1BaseNormSpace.baseSeminorm f = ‖f‖`. -/
theorem l1_baseSeminorm_eq_lp_norm (f : L1Seq) :
    l1BaseNormSpace.baseSeminorm f = ‖f‖ := by
  rw [l1_baseSeminorm_eq_tsum, lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp [Real.norm_eq_abs]

/-- `l1BaseNormSpace` is separated (`baseSeminorm f = 0 → f = 0`). -/
theorem l1_isSeparated : l1BaseNormSpace.IsSeparated := by
  intro f hf
  rw [l1_baseSeminorm_eq_lp_norm] at hf
  exact lp.norm_eq_zero_iff.mp hf

/-- Standard unit basis vectors `e_n` in `ℓ¹(ℕ)`. -/
noncomputable def l1BasisVec (n : ℕ) : L1Seq :=
  lp.single (1 : ℝ≥0∞) n (1 : ℝ)

theorem l1BasisVec_apply (n m : ℕ) :
    l1BasisVec n m = if m = n then 1 else 0 := by
  simp [l1BasisVec, lp.single_apply, Pi.single_apply]

/-- The family `(e_n)_{n : ℕ}` in `L1Seq` is `ℝ`-linearly independent. -/
theorem l1BasisVec_linearIndependent : LinearIndependent ℝ l1BasisVec := by
  refine linearIndependent_iff'.mpr fun s g hg i hi => ?_
  have heval := congrArg (fun x : L1Seq => x i) hg
  simp only [lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_zero, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  have hsingle : ∀ j ∈ s, j ≠ i → g j * l1BasisVec j i = 0 := fun j _ hj => by
    rw [l1BasisVec_apply, if_neg (Ne.symm hj), mul_zero]
  rw [Finset.sum_eq_single i hsingle (fun hni => absurd hi hni),
    l1BasisVec_apply, if_pos rfl, mul_one] at heval
  exact heval

/-- **Genuine Infinite Dimensionality (`l1BaseNormSpace_infinite_dim`):**
There is no `N : ℕ` and injective linear map `T : L1Seq →ₗ[ℝ] (Fin N → ℝ)`. -/
theorem l1BaseNormSpace_infinite_dim :
    ¬ ∃ (N : ℕ) (T : L1Seq →ₗ[ℝ] (Fin N → ℝ)), Function.Injective T := by
  rintro ⟨N, T, hInj⟩
  have hSub : LinearIndependent ℝ (fun k : Fin (N + 1) => l1BasisVec k.1) :=
    l1BasisVec_linearIndependent.comp Fin.val Fin.val_injective
  have hImg : LinearIndependent ℝ (fun k : Fin (N + 1) => T (l1BasisVec k.1)) :=
    hSub.map' T (LinearMap.ker_eq_bot.mpr hInj)
  have hCard := hImg.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at hCard
  omega

/-- Geometric sequence `n ↦ (1 / 2) ^ (n + 1)` in `L1Seq` (strictly positive at every `n : ℕ`). -/
noncomputable def geometricL1Seq : L1Seq :=
  ⟨fun n => (1 / 2 : ℝ) ^ (n + 1), (l1Seq_mem_iff_summable_abs _).mpr <| by
    have hGeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hMul := hGeom.mul_left (1 / 2 : ℝ)
    refine hMul.congr fun n => ?_
    rw [abs_of_nonneg (pow_nonneg (by norm_num) _), pow_succ']⟩

theorem geometricL1Seq_apply (n : ℕ) :
    geometricL1Seq n = (1 / 2 : ℝ) ^ (n + 1) :=
  rfl

theorem geometricL1Seq_tsum : ∑' n : ℕ, geometricL1Seq n = 1 := by
  have hGeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  calc
    ∑' n : ℕ, geometricL1Seq n
        = ∑' n : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := tsum_congr fun n => by
            rw [geometricL1Seq_apply, pow_succ']
    _ = (1 / 2 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := tsum_mul_left
    _ = (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 1 := by norm_num

/-- **Explicit Non-Finitely-Supported State (`geometricState`):**
Normalized state in `l1BaseNormSpace` with full support on `ℕ` (not finitely supported). -/
noncomputable def geometricState : State l1BaseNormSpace where
  val := geometricL1Seq
  pos n := pow_nonneg (by norm_num) _
  unit_one := geometricL1Seq_tsum

theorem geometricState_infinite_support :
    Set.Infinite { n : ℕ | geometricState.val n ≠ 0 } := by
  have hAll : { n : ℕ | geometricState.val n ≠ 0 } = Set.univ := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact pow_ne_zero (n + 1) (by norm_num)
  rw [hAll]
  exact Set.infinite_univ

/-- Trace-preserving positive Markov kernel on `ℕ`: nonnegative entries `k m n` with
`Summable (k m)` and `∑' n, k m n = 1` for every `m : ℕ`. -/
structure NatMarkovKernel where
  k : ℕ → ℕ → ℝ
  nonneg : ∀ m n : ℕ, 0 ≤ k m n
  summable_row : ∀ m : ℕ, Summable (fun n : ℕ => k m n)
  tsum_row_one : ∀ m : ℕ, ∑' n : ℕ, k m n = 1

theorem NatMarkovKernel.le_one (K : NatMarkovKernel) (m n : ℕ) : K.k m n ≤ 1 := by
  calc
    K.k m n ≤ ∑' j : ℕ, K.k m j :=
      (K.summable_row m).le_tsum n (fun j _ => K.nonneg m j)
    _ = 1 := K.tsum_row_one m

theorem NatMarkovKernel.prod_abs_summable (K : NatMarkovKernel) (f : L1Seq) :
    Summable (fun p : ℕ × ℕ => |f p.1 * K.k p.1 p.2|) := by
  refine (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr ⟨fun m => ?_, ?_⟩
  · have hEq : (fun n : ℕ => |f m * K.k m n|) = fun n => |f m| * K.k m n := by
      ext n
      rw [abs_mul, abs_of_nonneg (K.nonneg m n)]
    rw [hEq]
    exact (K.summable_row m).mul_left |f m|
  · have hEq : (fun m : ℕ => ∑' n : ℕ, |f m * K.k m n|) = fun m => |f m| := by
      ext m
      have h1 : (fun n : ℕ => |f m * K.k m n|) = fun n => |f m| * K.k m n := by
        ext n
        rw [abs_mul, abs_of_nonneg (K.nonneg m n)]
      rw [h1, tsum_mul_left, K.tsum_row_one m, mul_one]
    rw [hEq]
    exact l1Seq_summable_abs f

theorem NatMarkovKernel.prod_summable (K : NatMarkovKernel) (f : L1Seq) :
    Summable (fun p : ℕ × ℕ => f p.1 * K.k p.1 p.2) :=
  Summable.of_norm (by simpa [Real.norm_eq_abs] using K.prod_abs_summable f)

theorem NatMarkovKernel.col_abs_summable (K : NatMarkovKernel) (f : L1Seq) (n : ℕ) :
    Summable (fun m : ℕ => |f m * K.k m n|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_) (l1Seq_summable_abs f)
  rw [abs_mul, abs_of_nonneg (K.nonneg m n)]
  exact mul_le_of_le_one_right (abs_nonneg _) (K.le_one m n)

theorem NatMarkovKernel.col_summable (K : NatMarkovKernel) (f : L1Seq) (n : ℕ) :
    Summable (fun m : ℕ => f m * K.k m n) :=
  Summable.of_norm (by simpa [Real.norm_eq_abs] using K.col_abs_summable f n)

theorem NatMarkovKernel.push_memℓp (K : NatMarkovKernel) (f : L1Seq) :
    Memℓp (fun n : ℕ => ∑' m : ℕ, f m * K.k m n) (1 : ℝ≥0∞) := by
  rw [l1Seq_mem_iff_summable_abs]
  have hFinSwap : ∀ u : Finset ℕ,
      Summable (fun m : ℕ => ∑ n ∈ u, |f m * K.k m n|) ∧
        ∑ n ∈ u, ∑' m : ℕ, |f m * K.k m n| = ∑' m : ℕ, ∑ n ∈ u, |f m * K.k m n| := by
    intro u
    induction u using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      have ha : Summable (fun m : ℕ => |f m * K.k m a|) := K.col_abs_summable f a
      have hs : Summable (fun m : ℕ => ∑ n ∈ s, |f m * K.k m n|) := ih.1
      refine ⟨by simpa [Finset.sum_insert has] using ha.add hs, ?_⟩
      simp_rw [Finset.sum_insert has]
      rw [ih.2, ← Summable.tsum_add ha hs]
  refine summable_of_sum_le (fun _ => abs_nonneg _) (c := ∑' m : ℕ, |f m|) fun u => ?_
  have hStep1 : ∑ n ∈ u, |∑' m : ℕ, f m * K.k m n| ≤ ∑ n ∈ u, ∑' m : ℕ, |f m * K.k m n| := by
    refine Finset.sum_le_sum fun n _ => ?_
    have hn : Summable (fun m : ℕ => ‖f m * K.k m n‖) := by
      simp only [Real.norm_eq_abs]
      exact K.col_abs_summable f n
    have hle := norm_tsum_le_tsum_norm hn
    simp only [Real.norm_eq_abs] at hle
    exact hle
  have hStep2 : ∑' m : ℕ, ∑ n ∈ u, |f m * K.k m n| ≤ ∑' m : ℕ, |f m| := by
    refine Summable.tsum_le_tsum (fun m => ?_) (hFinSwap u).1 (l1Seq_summable_abs f)
    have hEq : (fun n : ℕ => |f m * K.k m n|) = fun n => |f m| * K.k m n := by
      ext n; rw [abs_mul, abs_of_nonneg (K.nonneg m n)]
    simp_rw [hEq, ← Finset.mul_sum]
    have hSumLe : ∑ n ∈ u, K.k m n ≤ 1 := by
      calc
        ∑ n ∈ u, K.k m n ≤ ∑' n : ℕ, K.k m n :=
          (K.summable_row m).sum_le_tsum u (fun n _ => K.nonneg m n)
        _ = 1 := K.tsum_row_one m
    exact mul_le_of_le_one_right (abs_nonneg _) hSumLe
  exact hStep1.trans (by rw [(hFinSwap u).2]; exact hStep2)

/-- Pushforward of `f : L1Seq` along a trace-preserving `NatMarkovKernel`. -/
noncomputable def NatMarkovKernel.push (K : NatMarkovKernel) (f : L1Seq) : L1Seq :=
  ⟨fun n => ∑' m : ℕ, f m * K.k m n, K.push_memℓp f⟩

/-- Lift any trace-preserving `NatMarkovKernel` to a `PositiveUnitMap l1BaseNormSpace l1BaseNormSpace`. -/
noncomputable def NatMarkovKernel.toChannel (K : NatMarkovKernel) :
    PositiveUnitMap l1BaseNormSpace l1BaseNormSpace where
  map :=
    { toFun := K.push
      map_add' := fun f g => by
        ext n
        rw [lp.coeFn_add, Pi.add_apply]
        change (∑' m : ℕ, (f + g) m * K.k m n) =
          (∑' m : ℕ, f m * K.k m n) + ∑' m : ℕ, g m * K.k m n
        have hEq : (fun m : ℕ => (f + g) m * K.k m n) =
            fun m => f m * K.k m n + g m * K.k m n := by
          ext m; rw [lp.coeFn_add, Pi.add_apply, add_mul]
        rw [hEq]
        exact Summable.tsum_add (K.col_summable f n) (K.col_summable g n)
      map_smul' := fun c f => by
        ext n
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        change (∑' m : ℕ, (c • f) m * K.k m n) = c * ∑' m : ℕ, f m * K.k m n
        have hEq : (fun m : ℕ => (c • f) m * K.k m n) =
            fun m => c * (f m * K.k m n) := by
          ext m; rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [hEq]
        exact tsum_mul_left }
  maps_cone := fun hf n =>
    tsum_nonneg fun m => mul_nonneg (hf m) (K.nonneg m n)
  preserves_trace := fun f => by
    change (∑' n : ℕ, ∑' m : ℕ, f m * K.k m n) = ∑' m : ℕ, f m
    have hProd := K.prod_summable f
    have hRow : ∀ m : ℕ, Summable (fun n : ℕ => f m * K.k m n) :=
      fun m => (K.summable_row m).mul_left (f m)
    have hCol : ∀ n : ℕ, Summable (fun m : ℕ => f m * K.k m n) :=
      fun n => K.col_summable f n
    rw [Summable.tsum_comm' hProd hRow hCol]
    refine tsum_congr fun m => ?_
    rw [tsum_mul_left, K.tsum_row_one m, mul_one]

/-- **Infinite-Dimensional `ℓ¹(ℕ)` Markov-Kernel DPI (`l1_nat_infinite_dim_operational_dpi`):**
Every trace-preserving positive Markov kernel on `ℕ` contracts `baseDist` on `l1BaseNormSpace`
across all (including full-support) states, via `PositiveUnitMap.baseDist_dpi`. -/
theorem l1_nat_infinite_dim_operational_dpi (K : NatMarkovKernel)
    (ρ σ : State l1BaseNormSpace) :
    l1BaseNormSpace.baseDist (K.toChannel.applyState ρ).val (K.toChannel.applyState σ).val ≤
      l1BaseNormSpace.baseDist ρ.val σ.val :=
  K.toChannel.baseDist_dpi ρ σ

/-- Explicit `tsum` corollary of `l1_nat_infinite_dim_operational_dpi`. -/
theorem l1_nat_infinite_dim_tsum_dpi (K : NatMarkovKernel)
    (ρ σ : State l1BaseNormSpace) :
    (1 / 2 : ℝ) * ∑' n : ℕ, |(∑' m : ℕ, ρ.val m * K.k m n) - (∑' m : ℕ, σ.val m * K.k m n)| ≤
      (1 / 2 : ℝ) * ∑' m : ℕ, |ρ.val m - σ.val m| := by
  have h := l1_nat_infinite_dim_operational_dpi K ρ σ
  unfold BaseNormSpace.baseDist at h
  rw [l1_baseSeminorm_eq_tsum, l1_baseSeminorm_eq_tsum] at h
  have hL : (∑' n : ℕ, |((K.toChannel.applyState ρ).val - (K.toChannel.applyState σ).val) n|) =
      ∑' n : ℕ, |(∑' m : ℕ, ρ.val m * K.k m n) - (∑' m : ℕ, σ.val m * K.k m n)| := by
    refine tsum_congr fun n => ?_
    rw [lp.coeFn_sub, Pi.sub_apply]
    rfl
  have hR : (∑' m : ℕ, |(ρ.val - σ.val) m|) = ∑' m : ℕ, |ρ.val m - σ.val m| := by
    refine tsum_congr fun m => ?_
    rw [lp.coeFn_sub, Pi.sub_apply]
  rw [hL, hR] at h
  exact h

end OperationalSpace.InfiniteDim
