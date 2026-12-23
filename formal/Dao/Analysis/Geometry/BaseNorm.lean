import Dao.Core.Dissipation.OrderedScale
import Dao.Core.Dissipation.QuasiMetric
import Dao.Core.Dissipation.ReservePool
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Unfolding
import Dao.Core.Meta
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic

/-!
# Real Ordered Scales, Base-Norm Spaces & Base-Seminorm DPI (`Dao.Analysis.Geometry.BaseNorm`)

Proved inside this model:
**Main theorem.** `orderUnitBaseSeminormEqSSup`: take a real vector space with a given generating
convex cone and a trace that is nonnegative on it. The base seminorm of `x` is the supremum of
`|2 * e x - trace x|` over linear functionals `e` with `0 ≤ e ≤ trace` on the cone.

- `baseSeminormDpi`: positive trace-preserving linear maps do not increase the base seminorm.
- `strictPosNotImpliesSeparated`: a strictly positive trace does not make it a norm.
- `simplexBaseSeminormEqL1`: on the finite simplex it is the `ℓ¹` norm.
- `realOrderedScale` and lemmas that link it to the ordered scales of Core.

External assumptions & scope (DE-30):
- Split from the former `Operational.lean` (§§1–3); Willems dissipativity and Euclidean projection
  geometry live in `Geometry.WillemsDissipative` and `Geometry.EuclideanProjection`.
- Standard Mathlib axioms only (`0 sorryAx`).

Contract:
- Domain-free Rank-1 substrate (`Dao.Analysis.Geometry`).
-/

namespace Dao.Analysis.Geometry.BaseNorm

open scoped BigOperators
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.OrderedScale
open Dao.Core.Dissipation.QuasiMetric
open Dao.Core.Dissipation.ReservePool

universe q u v w z

/-! ## 1. Real Ordered Scale & Core Scale Bridges -/

/-- Canonical real ordered additive scale (`0`, `+`, `≤`) instantiating `OrderedScale ℝ`. -/
@[refines Dao.Core.Dissipation.OrderedScale.OrderedScale]
def realOrderedScale : OrderedScale ℝ where
  zero := 0
  add := (· + ·)
  le := (· ≤ ·)
  leRefl := fun _ => le_rfl
  leTrans := fun h₁ h₂ => le_trans h₁ h₂
  zeroAdd := zero_add
  addZero := add_zero
  addLeAdd := fun h₁ h₂ => add_le_add h₁ h₂

/-- `realOrderedScale` is right-cancellative: `a + c ≤ b + c` implies `a ≤ b`. -/
theorem realOrderedScaleRightCancellative : RightCancellative realOrderedScale :=
  fun {_ _ _} h => le_of_add_le_add_right h

/-- `realOrderedScale` satisfies four-term addition interchange. -/
theorem realOrderedScaleInterchange : Interchange realOrderedScale :=
  fun a b c d => add_add_add_comm a b c d

/-- Multiplication by a nonnegative real scalar as a `Weight realOrderedScale`. -/
noncomputable def realWeight (w : ℝ) (hw : 0 ≤ w) : Weight realOrderedScale where
  map := fun a => w * a
  mono := fun h => mul_le_mul_of_nonneg_left h hw
  mapAdd := fun a b => mul_add w a b

/-- List-indexed `realOrderedScale.sum` equals `List.sum` of mapped values. -/
theorem realOrderedScaleSumList {ι : Type q} (f : ι → ℝ) :
    ∀ l : List ι, realOrderedScale.sum l f = (l.map f).sum
  | [] => rfl
  | j :: l => congrArg (f j + ·) (realOrderedScaleSumList f l)

/-- `realOrderedScale.sum` over `Finset.univ.toList` equals the `Finset` sum. -/
theorem realOrderedScaleSumUniv {ι : Type q} [Fintype ι] (f : ι → ℝ) :
    realOrderedScale.sum Finset.univ.toList f = ∑ i : ι, f i :=
  (realOrderedScaleSumList f _).trans (Finset.sum_map_toList Finset.univ f)

/-! ## 2. Base-Norm Spaces, Normalized States & Universal Base-Seminorm DPI -/

/-- Operational base-norm space on a real vector space `V`: a generating convex positive cone
`cone` paired with a linear trace functional `trace : V →ₗ[ℝ] ℝ` nonnegative on `cone`. -/
structure BaseNormSpace (V : Type u) [AddCommGroup V] [Module ℝ V] where
  cone : V → Prop
  coneZero : cone 0
  coneAdd : ∀ {x y : V}, cone x → cone y → cone (x + y)
  coneSmul : ∀ {c : ℝ} {x : V}, 0 ≤ c → cone x → cone (c • x)
  generating : ∀ x : V, ∃ p q : V, cone p ∧ cone q ∧ x = p - q
  trace : V →ₗ[ℝ] ℝ
  traceNonneg : ∀ {x : V}, cone x → 0 ≤ trace x

/-- Set of total trace weights `trace p + trace q` over all cone decompositions `x = p - q`. -/
def BaseNormSpace.splitSet {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x : V) : Set ℝ :=
  { r : ℝ | ∃ p q : V, B.cone p ∧ B.cone q ∧ x = p - q ∧ r = B.trace p + B.trace q }

/-- Intrinsic split base seminorm `sInf { trace p + trace q | p, q ∈ cone, x = p - q }`. -/
noncomputable def BaseNormSpace.baseSeminorm {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x : V) : ℝ :=
  sInf (B.splitSet x)

theorem BaseNormSpace.splitSetNonempty {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x : V) : (B.splitSet x).Nonempty := by
  obtain ⟨p, q, hp, hq, hEq⟩ := B.generating x
  exact ⟨B.trace p + B.trace q, p, q, hp, hq, hEq, rfl⟩

theorem BaseNormSpace.splitSetBddBelow {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x : V) : BddBelow (B.splitSet x) := by
  refine ⟨0, ?_⟩
  rintro r ⟨p, q, hp, hq, _, rfl⟩
  exact add_nonneg (B.traceNonneg hp) (B.traceNonneg hq)

theorem BaseNormSpace.baseSeminormNonneg {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x : V) : 0 ≤ B.baseSeminorm x :=
  le_csInf (B.splitSetNonempty x) fun _ ⟨_, _, hp, hq, _, hr⟩ =>
    hr ▸ add_nonneg (B.traceNonneg hp) (B.traceNonneg hq)

theorem BaseNormSpace.baseSeminormLeOfSplit {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) {x p q : V} (hp : B.cone p) (hq : B.cone q) (hEq : x = p - q) :
    B.baseSeminorm x ≤ B.trace p + B.trace q :=
  csInf_le (B.splitSetBddBelow x) ⟨p, q, hp, hq, hEq, rfl⟩

theorem BaseNormSpace.leBaseSeminorm {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) {x : V} {a : ℝ}
    (h : ∀ p q : V, B.cone p → B.cone q → x = p - q → a ≤ B.trace p + B.trace q) :
    a ≤ B.baseSeminorm x :=
  le_csInf (B.splitSetNonempty x) fun _ ⟨p, q, hp, hq, hEq, hr⟩ =>
    hr ▸ h p q hp hq hEq

theorem BaseNormSpace.baseSeminormZero {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) : B.baseSeminorm 0 = 0 := by
  apply le_antisymm _ (B.baseSeminormNonneg 0)
  have h := B.baseSeminormLeOfSplit B.coneZero B.coneZero (sub_zero (0 : V)).symm
  simpa using h

theorem BaseNormSpace.absTraceLeBaseSeminorm {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x : V) : |B.trace x| ≤ B.baseSeminorm x := by
  refine B.leBaseSeminorm fun p q hp hq hEq => ?_
  rw [hEq, map_sub]
  have hp0 : 0 ≤ B.trace p := B.traceNonneg hp
  have hq0 : 0 ≤ B.trace q := B.traceNonneg hq
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg hp0, abs_of_nonneg hq0])

theorem BaseNormSpace.baseSeminormOfCone {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) {x : V} (hx : B.cone x) : B.baseSeminorm x = B.trace x := by
  apply le_antisymm
  · have h := B.baseSeminormLeOfSplit hx B.coneZero (sub_zero x).symm
    simpa using h
  · have h := B.absTraceLeBaseSeminorm x
    rwa [abs_of_nonneg (B.traceNonneg hx)] at h

theorem BaseNormSpace.baseSeminormNeg {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x : V) : B.baseSeminorm (-x) = B.baseSeminorm x := by
  unfold BaseNormSpace.baseSeminorm
  congr 1
  ext r
  constructor <;> rintro ⟨p, q, hp, hq, hEq, hr⟩
  · refine ⟨q, p, hq, hp, ?_, ?_⟩
    · rw [← neg_neg x, hEq, neg_sub]
    · linarith
  · refine ⟨q, p, hq, hp, ?_, ?_⟩
    · rw [hEq, neg_sub]
    · linarith

theorem BaseNormSpace.baseSeminormAddLe {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x y : V) :
    B.baseSeminorm (x + y) ≤ B.baseSeminorm x + B.baseSeminorm y := by
  have h1 : ∀ r₁ ∈ B.splitSet x, B.baseSeminorm (x + y) - B.baseSeminorm y ≤ r₁ := by
    rintro r₁ ⟨p₁, q₁, hp₁, hq₁, hEq₁, rfl⟩
    have h2 : ∀ r₂ ∈ B.splitSet y, B.baseSeminorm (x + y) - (B.trace p₁ + B.trace q₁) ≤ r₂ := by
      rintro r₂ ⟨p₂, q₂, hp₂, hq₂, hEq₂, rfl⟩
      have hle := B.baseSeminormLeOfSplit (x := x + y) (B.coneAdd hp₁ hp₂) (B.coneAdd hq₁ hq₂)
        (by rw [hEq₁, hEq₂, sub_add_sub_comm])
      rw [map_add, map_add] at hle
      linarith
    have hleY : B.baseSeminorm (x + y) - (B.trace p₁ + B.trace q₁) ≤ B.baseSeminorm y :=
      le_csInf (B.splitSetNonempty y) h2
    linarith
  have hleX : B.baseSeminorm (x + y) - B.baseSeminorm y ≤ B.baseSeminorm x :=
    le_csInf (B.splitSetNonempty x) h1
  linarith

theorem BaseNormSpace.baseSeminormSubLe {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x y : V) :
    B.baseSeminorm (x - y) ≤ B.baseSeminorm x + B.baseSeminorm y := by
  rw [sub_eq_add_neg, ← B.baseSeminormNeg y]
  exact B.baseSeminormAddLe x (-y)

theorem BaseNormSpace.baseSeminormSmulNonnegLe {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) {c : ℝ} (hc : 0 ≤ c) (x : V) :
    B.baseSeminorm (c • x) ≤ c * B.baseSeminorm x := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [B.baseSeminormZero]
  · have hinv : c⁻¹ * B.baseSeminorm (c • x) ≤ B.baseSeminorm x := by
      refine B.leBaseSeminorm fun p q hp hq hEq => ?_
      have hsplit : c • x = c • p - c • q := by rw [hEq, smul_sub]
      have hle := B.baseSeminormLeOfSplit (B.coneSmul hc hp) (B.coneSmul hc hq) hsplit
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_add] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc)
      rwa [inv_mul_cancel_left₀ (ne_of_gt hcpos)] at hmul
    have hmul := mul_le_mul_of_nonneg_left hinv hc
    rwa [mul_inv_cancel_left₀ (ne_of_gt hcpos)] at hmul

theorem BaseNormSpace.baseSeminormSmulNonneg {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) {c : ℝ} (hc : 0 ≤ c) (x : V) :
    B.baseSeminorm (c • x) = c * B.baseSeminorm x := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [B.baseSeminormZero]
  · apply le_antisymm (B.baseSeminormSmulNonnegLe hc x)
    have hback := B.baseSeminormSmulNonnegLe (inv_nonneg.mpr hc) (c • x)
    rw [inv_smul_smul₀ (ne_of_gt hcpos)] at hback
    have hmul := mul_le_mul_of_nonneg_left hback hc
    rwa [mul_inv_cancel_left₀ (ne_of_gt hcpos)] at hmul

theorem BaseNormSpace.baseSeminormSmul {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (c : ℝ) (x : V) :
    B.baseSeminorm (c • x) = |c| * B.baseSeminorm x := by
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, B.baseSeminormSmulNonneg hc]
  · rw [abs_of_nonpos hc]
    have hneg : c • x = -((-c) • x) := by rw [neg_smul, neg_neg]
    rw [hneg, B.baseSeminormNeg, B.baseSeminormSmulNonneg (neg_nonneg.mpr hc)]

/-- Normalized state in a `BaseNormSpace`: an element of `cone` with `trace val = 1`. -/
structure State {V : Type u} [AddCommGroup V] [Module ℝ V] (B : BaseNormSpace V) where
  val : V
  pos : B.cone val
  unitOne : B.trace val = 1

theorem State.ext {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    {ρ σ : State B} (h : ρ.val = σ.val) : ρ = σ := by
  cases ρ
  cases σ
  cases h
  rfl

/-- Convex mixture `(1 - lam) • ρ + lam • σ` of normalized states for `lam ∈ [0, 1]`. -/
def mixState {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ρ σ : State B) : State B where
  val := (1 - lam) • ρ.val + lam • σ.val
  pos := B.coneAdd (B.coneSmul (sub_nonneg.mpr h1) ρ.pos) (B.coneSmul h0 σ.pos)
  unitOne := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ρ.unitOne, σ.unitOne]
    ring

theorem mixStateVal {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ρ σ : State B) :
    (mixState lam h0 h1 ρ σ).val = (1 - lam) • ρ.val + lam • σ.val :=
  rfl

/-- Normalized base-seminorm distance `(1 / 2) * baseSeminorm (x - y)`. -/
noncomputable def BaseNormSpace.baseDist {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x y : V) : ℝ :=
  (1 / 2 : ℝ) * B.baseSeminorm (x - y)

theorem BaseNormSpace.baseDistNonneg {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x y : V) : 0 ≤ B.baseDist x y :=
  mul_nonneg (by norm_num) (B.baseSeminormNonneg (x - y))

theorem BaseNormSpace.baseDistSelf {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x : V) : B.baseDist x x = 0 := by
  simp [BaseNormSpace.baseDist, B.baseSeminormZero]

theorem BaseNormSpace.baseDistSymm {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x y : V) : B.baseDist x y = B.baseDist y x := by
  unfold BaseNormSpace.baseDist
  rw [← neg_sub y x, B.baseSeminormNeg]

theorem BaseNormSpace.baseDistTriangle {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x y z : V) :
    B.baseDist x z ≤ B.baseDist x y + B.baseDist y z := by
  unfold BaseNormSpace.baseDist
  have hsub : x - z = (x - y) + (y - z) := (sub_add_sub_cancel x y z).symm
  rw [hsub]
  have hadd := B.baseSeminormAddLe (x - y) (y - z)
  linarith

/-- Vector-level `QuasiDist realOrderedScale V` induced by `B.baseDist`. -/
noncomputable def BaseNormSpace.toQuasiDist {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) : QuasiDist realOrderedScale V where
  d := B.baseDist
  refl := B.baseDistSelf
  tri := B.baseDistTriangle

/-- State-level `QuasiDist realOrderedScale (State B)` induced by `B.baseDist`. -/
noncomputable def BaseNormSpace.stateToQuasiDist {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) : QuasiDist realOrderedScale (State B) where
  d ρ σ := B.baseDist ρ.val σ.val
  refl ρ := B.baseDistSelf ρ.val
  tri ρ τ σ := B.baseDistTriangle ρ.val τ.val σ.val

/-- Exact scaling of `baseDist` under convex mixing with a shared anchor `σ₀`. -/
theorem baseDistMixStateEq {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ρ σ σ₀ : State B) :
    B.baseDist (mixState lam h0 h1 ρ σ₀).val (mixState lam h0 h1 σ σ₀).val =
      (1 - lam) * B.baseDist ρ.val σ.val := by
  unfold BaseNormSpace.baseDist
  have hdiff : (mixState lam h0 h1 ρ σ₀).val - (mixState lam h0 h1 σ σ₀).val =
      (1 - lam) • (ρ.val - σ.val) := by
    rw [mixStateVal, mixStateVal, add_sub_add_right_eq_sub, smul_sub]
  rw [hdiff, B.baseSeminormSmulNonneg (sub_nonneg.mpr h1)]
  ring

/-- Universal contraction of convex mixing with a shared anchor `σ₀`. -/
theorem baseDistMixStateLe {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ρ σ σ₀ : State B) :
    B.baseDist (mixState lam h0 h1 ρ σ₀).val (mixState lam h0 h1 σ σ₀).val ≤
      (1 - lam) * B.baseDist ρ.val σ.val :=
  le_of_eq (baseDistMixStateEq lam h0 h1 ρ σ σ₀)

/-- Joint convexity of `baseDist` under convex mixing of pairs of states. -/
theorem baseDistMixStatePairLe {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ρ₁ ρ₂ σ₁ σ₂ : State B) :
    B.baseDist (mixState lam h0 h1 ρ₁ σ₁).val (mixState lam h0 h1 ρ₂ σ₂).val ≤
      (1 - lam) * B.baseDist ρ₁.val ρ₂.val + lam * B.baseDist σ₁.val σ₂.val := by
  unfold BaseNormSpace.baseDist
  have hdiff : (mixState lam h0 h1 ρ₁ σ₁).val - (mixState lam h0 h1 ρ₂ σ₂).val =
      (1 - lam) • (ρ₁.val - ρ₂.val) + lam • (σ₁.val - σ₂.val) := by
    rw [mixStateVal, mixStateVal, add_sub_add_comm, smul_sub, smul_sub]
  rw [hdiff]
  have hle := B.baseSeminormAddLe ((1 - lam) • (ρ₁.val - ρ₂.val)) (lam • (σ₁.val - σ₂.val))
  rw [B.baseSeminormSmulNonneg (sub_nonneg.mpr h1), B.baseSeminormSmulNonneg h0] at hle
  linarith

/-- Separation predicate: `baseSeminorm` vanishes only at `0`. -/
def BaseNormSpace.IsSeparated {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) : Prop :=
  ∀ x : V, B.baseSeminorm x = 0 → x = 0

/-- Explicit `ℝ × ℝ` space with cone `{(0, 0)} ∪ {(x, y) | 0 < y}` and `trace (x, y) = y`. -/
def nonSeparatedCounterexample : BaseNormSpace (ℝ × ℝ) where
  cone v := (v.1 = 0 ∧ v.2 = 0) ∨ 0 < v.2
  coneZero := Or.inl ⟨rfl, rfl⟩
  coneAdd := by
    intro x y hx hy
    rcases hx with ⟨hx1, hx2⟩ | hx2
    · rcases hy with ⟨hy1, hy2⟩ | hy2
      · exact Or.inl ⟨by simp [hx1, hy1], by simp [hx2, hy2]⟩
      · exact Or.inr (by simp [hx2, hy2])
    · rcases hy with ⟨_, hy2⟩ | hy2
      · exact Or.inr (by simp [hx2, hy2])
      · exact Or.inr (add_pos hx2 hy2)
  coneSmul := by
    intro c x hc hx
    rcases eq_or_lt_of_le hc with rfl | hcpos
    · exact Or.inl ⟨by simp, by simp⟩
    · rcases hx with ⟨hx1, hx2⟩ | hx2
      · exact Or.inl ⟨by simp [hx1], by simp [hx2]⟩
      · exact Or.inr (mul_pos hcpos hx2)
  generating := by
    intro v
    refine ⟨(v.1, v.2 + (|v.2| + 1)), (0, |v.2| + 1), ?_, ?_, ?_⟩
    · exact Or.inr (by linarith [neg_abs_le v.2])
    · exact Or.inr (by linarith [abs_nonneg v.2])
    · ext <;> simp
  trace := LinearMap.snd ℝ ℝ ℝ
  traceNonneg := by
    intro v hv
    rcases hv with ⟨_, hv2⟩ | hv2
    · simp [hv2]
    · exact le_of_lt hv2

/-- Strict positivity of `trace` on nonzero cone elements does not imply `baseSeminorm` separation. -/
theorem strictPosNotImpliesSeparated :
    ∃ B : BaseNormSpace (ℝ × ℝ),
      (∀ v : ℝ × ℝ, B.cone v → v ≠ 0 → 0 < B.trace v) ∧ ¬ B.IsSeparated := by
  refine ⟨nonSeparatedCounterexample, ?_, ?_⟩
  · intro v hv hne
    rcases hv with ⟨h1, h2⟩ | h2
    · exact False.elim (hne (Prod.ext h1 h2))
    · exact h2
  · intro hSep
    have hnorm0 : nonSeparatedCounterexample.baseSeminorm (1, 0) = 0 := by
      have hnonneg : 0 ≤ nonSeparatedCounterexample.baseSeminorm (1, 0) :=
        nonSeparatedCounterexample.baseSeminormNonneg (1, 0)
      by_contra hne0
      have hpos : 0 < nonSeparatedCounterexample.baseSeminorm (1, 0) :=
        lt_of_le_of_ne hnonneg (Ne.symm hne0)
      let ε : ℝ := nonSeparatedCounterexample.baseSeminorm (1, 0) / 4
      have hε : 0 < ε := by dsimp [ε]; linarith
      have hp : nonSeparatedCounterexample.cone (1, ε) := Or.inr hε
      have hq : nonSeparatedCounterexample.cone (0, ε) := Or.inr hε
      have hEq : ((1 : ℝ), (0 : ℝ)) = (1, ε) - (0, ε) := by ext <;> simp
      have hle := nonSeparatedCounterexample.baseSeminormLeOfSplit hp hq hEq
      have hunit : nonSeparatedCounterexample.trace (1, ε) +
          nonSeparatedCounterexample.trace (0, ε) = 2 * ε := by
        change ε + ε = 2 * ε
        ring
      rw [hunit] at hle
      dsimp [ε] at hle
      linarith
    have heq0 : ((1 : ℝ), (0 : ℝ)) = (0, 0) := hSep (1, 0) hnorm0
    have h10 : (1 : ℝ) = 0 := congrArg Prod.fst heq0
    norm_num at h10

/-- Positive trace-preserving linear map between base-norm spaces. -/
structure PositiveUnitMap {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    (B₁ : BaseNormSpace V₁) (B₂ : BaseNormSpace V₂) where
  map : V₁ →ₗ[ℝ] V₂
  mapsCone : ∀ {x : V₁}, B₁.cone x → B₂.cone (map x)
  preservesTrace : ∀ x : V₁, B₂.trace (map x) = B₁.trace x

/-- Identity positive unit map on `B`. -/
def PositiveUnitMap.id {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) : PositiveUnitMap B B where
  map := LinearMap.id
  mapsCone := fun h => h
  preservesTrace := fun _ => rfl

/-- Sequential composition of positive unit maps. -/
def PositiveUnitMap.comp {V₁ : Type u} {V₂ : Type v} {V₃ : Type w}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup V₃] [Module ℝ V₃]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂} {B₃ : BaseNormSpace V₃}
    (Ψ : PositiveUnitMap B₂ B₃) (Φ : PositiveUnitMap B₁ B₂) :
    PositiveUnitMap B₁ B₃ where
  map := Ψ.map.comp Φ.map
  mapsCone := fun h => Ψ.mapsCone (Φ.mapsCone h)
  preservesTrace := fun x => (Ψ.preservesTrace (Φ.map x)).trans (Φ.preservesTrace x)

/-- Action of a positive unit map on normalized states. -/
def PositiveUnitMap.applyState {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : PositiveUnitMap B₁ B₂) (ρ : State B₁) : State B₂ where
  val := Φ.map ρ.val
  pos := Φ.mapsCone ρ.pos
  unitOne := (Φ.preservesTrace ρ.val).trans ρ.unitOne

/-- **Universal Base-Seminorm Data Processing Inequality (P2 construction):**
every positive trace-preserving linear map is non-expansive in the intrinsic split base seminorm. -/
@[pillar P2 construction, analogous_to Dao.Core.Dissipation.QuasiMetric.dpiScaleComp]
theorem baseSeminormDpi {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : PositiveUnitMap B₁ B₂) (x : V₁) :
    B₂.baseSeminorm (Φ.map x) ≤ B₁.baseSeminorm x := by
  refine B₁.leBaseSeminorm fun p q hp hq hEq => ?_
  have hmap : Φ.map x = Φ.map p - Φ.map q := by rw [hEq, map_sub]
  have hle := B₂.baseSeminormLeOfSplit (Φ.mapsCone hp) (Φ.mapsCone hq) hmap
  simpa [Φ.preservesTrace p, Φ.preservesTrace q] using hle

/-- Vector-level `IsScaleDPI` for every `PositiveUnitMap`. -/
theorem baseDistVecDpi {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : PositiveUnitMap B₁ B₂) :
    IsScaleDPI B₁.toQuasiDist B₂.toQuasiDist Φ.map := by
  intro x y
  change B₂.baseDist (Φ.map x) (Φ.map y) ≤ B₁.baseDist x y
  unfold BaseNormSpace.baseDist
  rw [← map_sub]
  exact mul_le_mul_of_nonneg_left (baseSeminormDpi Φ (x - y)) (by norm_num)

/-- State-level `IsScaleDPI` for every `PositiveUnitMap`. -/
theorem baseDistDpi {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : PositiveUnitMap B₁ B₂) :
    IsScaleDPI B₁.stateToQuasiDist B₂.stateToQuasiDist Φ.applyState :=
  fun ρ σ => baseDistVecDpi Φ ρ.val σ.val

/-- Sequential composition of positive unit maps obeys `IsScaleDPI` via `dpiScaleComp`. -/
theorem baseDistCompDpi {V₁ : Type u} {V₂ : Type v} {V₃ : Type w}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup V₃] [Module ℝ V₃]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂} {B₃ : BaseNormSpace V₃}
    (Ψ : PositiveUnitMap B₂ B₃) (Φ : PositiveUnitMap B₁ B₂) :
    IsScaleDPI B₁.stateToQuasiDist B₃.stateToQuasiDist (Ψ.applyState ∘ Φ.applyState) :=
  dpiScaleComp (baseDistDpi Ψ) (baseDistDpi Φ)

/-- Hahn–Banach dual attainment for `baseSeminorm` on any `BaseNormSpace`. -/
theorem BaseNormSpace.existsUnitDualAttainingBaseSeminorm {V : Type u}
    [AddCommGroup V] [Module ℝ V] (B : BaseNormSpace V) (x₀ : V) :
    ∃ φ : V →ₗ[ℝ] ℝ, φ x₀ = B.baseSeminorm x₀ ∧ ∀ y : V, |φ y| ≤ B.baseSeminorm y := by
  let f : V →ₗ.[ℝ] ℝ :=
    LinearPMap.mkSpanSingleton' x₀ (B.baseSeminorm x₀) fun c hc => by
      have h0 : |c| * B.baseSeminorm x₀ = 0 := by
        rw [← B.baseSeminormSmul c x₀, hc, B.baseSeminormZero]
      rcases mul_eq_zero.mp h0 with h | h
      · simp [abs_eq_zero.mp h]
      · simp [h]
  have hf : ∀ x : f.domain, f x ≤ B.baseSeminorm x := by
    rintro ⟨x, hx⟩
    rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    have hfx : f ⟨c • x₀, hx⟩ = c * B.baseSeminorm x₀ :=
      LinearPMap.mkSpanSingleton'_apply _ _ _ c hx
    change f ⟨c • x₀, hx⟩ ≤ B.baseSeminorm (c • x₀)
    rw [hfx, B.baseSeminormSmul]
    exact mul_le_mul_of_nonneg_right (le_abs_self c) (B.baseSeminormNonneg x₀)
  obtain ⟨φ, hφExt, hφLe⟩ :=
    exists_extension_of_le_sublinear f B.baseSeminorm
      (fun c hc x => B.baseSeminormSmulNonneg (le_of_lt hc) x)
      B.baseSeminormAddLe hf
  refine ⟨φ, ?_, ?_⟩
  · have hx₀ : x₀ ∈ f.domain := Submodule.mem_span_singleton_self x₀
    exact (hφExt ⟨x₀, hx₀⟩).trans (LinearPMap.mkSpanSingleton'_apply_self _ _ _ hx₀)
  · intro y
    refine abs_le.mpr ⟨?_, hφLe y⟩
    have hneg : φ (-y) ≤ B.baseSeminorm (-y) := hφLe (-y)
    rw [map_neg, B.baseSeminormNeg] at hneg
    linarith

/-- Order-interval effect predicate on a `BaseNormSpace`: `0 ≤ e p ≤ B.trace p` on `cone`. -/
def BaseNormSpace.IsOrderUnitInterval {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (e : V →ₗ[ℝ] ℝ) : Prop :=
  ∀ p : V, B.cone p → 0 ≤ e p ∧ e p ≤ B.trace p

theorem absTwoMulIntervalSubTraceLeBaseSeminorm {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (e : V →ₗ[ℝ] ℝ) (he : B.IsOrderUnitInterval e) (x : V) :
    |2 * e x - B.trace x| ≤ B.baseSeminorm x := by
  refine B.leBaseSeminorm fun p q hp hq hEq => ?_
  have hpLe : |2 * e p - B.trace p| ≤ B.trace p :=
    abs_le.mpr ⟨by linarith [(he p hp).1], by linarith [(he p hp).2]⟩
  have hqLe : |2 * e q - B.trace q| ≤ B.trace q :=
    abs_le.mpr ⟨by linarith [(he q hq).1], by linarith [(he q hq).2]⟩
  have hsub : 2 * e x - B.trace x = (2 * e p - B.trace p) - (2 * e q - B.trace q) := by
    rw [hEq, map_sub, map_sub]
    ring
  rw [hsub]
  exact (abs_sub _ _).trans (add_le_add hpLe hqLe)

theorem existsOrderUnitIntervalAttainingBaseSeminorm {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x₀ : V) :
    ∃ e : V →ₗ[ℝ] ℝ, B.IsOrderUnitInterval e ∧ |2 * e x₀ - B.trace x₀| = B.baseSeminorm x₀ := by
  obtain ⟨φ, hφX₀, hφLe⟩ := B.existsUnitDualAttainingBaseSeminorm x₀
  let e : V →ₗ[ℝ] ℝ := (1 / 2 : ℝ) • (φ + B.trace)
  refine ⟨e, ?_, ?_⟩
  · intro p hp
    have hφp : |φ p| ≤ B.trace p := by
      simpa [B.baseSeminormOfCone hp] using hφLe p
    have hbounds := abs_le.mp hφp
    have heP : e p = (1 / 2 : ℝ) * (φ p + B.trace p) := by
      simp [e]
      ring
    rw [heP]
    exact ⟨by linarith, by linarith⟩
  · have heX₀ : e x₀ = (1 / 2 : ℝ) * (φ x₀ + B.trace x₀) := by
      simp [e]
      ring
    rw [heX₀, hφX₀]
    have hcancel : 2 * ((1 / 2 : ℝ) * (B.baseSeminorm x₀ + B.trace x₀)) - B.trace x₀ =
        B.baseSeminorm x₀ := by ring
    rw [hcancel, abs_of_nonneg (B.baseSeminormNonneg x₀)]

/-- Exact order-unit duality: `baseSeminorm x₀` equals the supremum over `[0, trace]` intervals. -/
theorem orderUnitBaseSeminormEqSSup {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x₀ : V) :
    sSup { r : ℝ | ∃ e : V →ₗ[ℝ] ℝ, B.IsOrderUnitInterval e ∧ r = |2 * e x₀ - B.trace x₀| } =
      B.baseSeminorm x₀ := by
  obtain ⟨e₀, he₀, hAtt⟩ := existsOrderUnitIntervalAttainingBaseSeminorm B x₀
  have hBdd : BddAbove
      { r : ℝ | ∃ e : V →ₗ[ℝ] ℝ, B.IsOrderUnitInterval e ∧ r = |2 * e x₀ - B.trace x₀| } :=
    ⟨B.baseSeminorm x₀, fun _ ⟨e, he, hr⟩ =>
      hr ▸ absTwoMulIntervalSubTraceLeBaseSeminorm e he x₀⟩
  apply le_antisymm
  · refine csSup_le ⟨|2 * e₀ x₀ - B.trace x₀|, e₀, he₀, rfl⟩ ?_
    rintro _ ⟨e, he, rfl⟩
    exact absTwoMulIntervalSubTraceLeBaseSeminorm e he x₀
  · rw [← hAtt]
    exact le_csSup hBdd ⟨e₀, he₀, rfl⟩

/-! ## 3. Finite Simplex Base-Norm Space (`ℓ¹` Instance) -/

theorem realEqPosSubNeg (x : ℝ) : x = max x 0 - max (-x) 0 := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]

theorem absEqPosAddNeg (x : ℝ) : |x| = max x 0 + max (-x) 0 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero]
  · rw [abs_of_nonpos hx, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_add]

/-- Summation linear functional `f ↦ ∑ u, f u` on finite real functions `U → ℝ`. -/
def simplexUnit (U : Type*) [Fintype U] : (U → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ u : U, f u
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

theorem simplexUnitApply {U : Type*} [Fintype U] (f : U → ℝ) :
    simplexUnit U f = ∑ u : U, f u :=
  rfl

/-- Canonical finite-dimensional simplex `BaseNormSpace` on `U → ℝ`. -/
def simplexBaseNormSpace (U : Type*) [Fintype U] : BaseNormSpace (U → ℝ) where
  cone f := ∀ u : U, 0 ≤ f u
  coneZero _ := le_rfl
  coneAdd hf hg u := add_nonneg (hf u) (hg u)
  coneSmul hc hf u := mul_nonneg hc (hf u)
  generating f :=
    ⟨fun u => max (f u) 0, fun u => max (-f u) 0,
     fun _ => le_max_right _ _, fun _ => le_max_right _ _,
     funext fun u => realEqPosSubNeg (f u)⟩
  trace := simplexUnit U
  traceNonneg hf := Finset.sum_nonneg fun u _ => hf u

/-- Exact `ℓ¹` norm characterization on `simplexBaseNormSpace U`. -/
theorem simplexBaseSeminormEqL1 {U : Type*} [Fintype U] (f : U → ℝ) :
    (simplexBaseNormSpace U).baseSeminorm f = ∑ u : U, |f u| := by
  apply le_antisymm
  · let p : U → ℝ := fun u => max (f u) 0
    let q : U → ℝ := fun u => max (-f u) 0
    have hp : (simplexBaseNormSpace U).cone p := fun _ => le_max_right _ _
    have hq : (simplexBaseNormSpace U).cone q := fun _ => le_max_right _ _
    have hEq : f = p - q := funext fun u => realEqPosSubNeg (f u)
    have hle := (simplexBaseNormSpace U).baseSeminormLeOfSplit hp hq hEq
    have hsum : (simplexBaseNormSpace U).trace p + (simplexBaseNormSpace U).trace q =
        ∑ u : U, |f u| := by
      change (∑ u : U, max (f u) 0) + (∑ u : U, max (-f u) 0) = ∑ u : U, |f u|
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => (absEqPosAddNeg (f u)).symm
    rwa [hsum] at hle
  · refine (simplexBaseNormSpace U).leBaseSeminorm fun p q hp hq hEq => ?_
    change ∑ u : U, |f u| ≤ (∑ u : U, p u) + (∑ u : U, q u)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    have hu : f u = p u - q u := congrFun hEq u
    rw [hu]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hp u), abs_of_nonneg (hq u)])

/-- `simplexBaseNormSpace U` is separated: `baseSeminorm f = 0 → f = 0`. -/
theorem simplexIsSeparated (U : Type*) [Fintype U] :
    (simplexBaseNormSpace U).IsSeparated := by
  intro f hf
  rw [simplexBaseSeminormEqL1] at hf
  have hall : ∀ u ∈ (Finset.univ : Finset U), |f u| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun u _ => abs_nonneg (f u)).mp hf
  funext u
  exact abs_eq_zero.mp (hall u (Finset.mem_univ u))

/-- Point-mass indicator vector `u' ↦ if u' = u then 1 else 0`. -/
def simplexDiracVec {U : Type*} [DecidableEq U] (u : U) : U → ℝ :=
  fun u' => if u' = u then 1 else 0

/-- Normalized Dirac point-mass state at `u : U` in `simplexBaseNormSpace U`. -/
def simplexDiracState {U : Type*} [Fintype U] [DecidableEq U] (u : U) :
    State (simplexBaseNormSpace U) where
  val := simplexDiracVec u
  pos u' := by
    dsimp only [simplexDiracVec]
    split_ifs <;> norm_num
  unitOne := by
    change ∑ u' : U, (if u' = u then (1 : ℝ) else 0) = 1
    simp

theorem vecEqSumDirac {U : Type*} [Fintype U] [DecidableEq U] (f : U → ℝ) :
    f = ∑ u : U, f u • simplexDiracVec u := by
  funext u₀
  rw [Finset.sum_apply]
  change f u₀ = ∑ u : U, f u * (if u₀ = u then (1 : ℝ) else 0)
  rw [Finset.sum_eq_single u₀]
  · simp
  · intro u _ hu
    simp [Ne.symm hu]
  · intro hmem
    exact absurd (Finset.mem_univ u₀) hmem

theorem linearMapSimplexEqSum {U : Type*} [Fintype U] [DecidableEq U]
    (φ : (U → ℝ) →ₗ[ℝ] ℝ) (x : U → ℝ) :
    φ x = ∑ u : U, x u * φ (simplexDiracVec u) := by
  conv_lhs => rw [vecEqSumDirac x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul, smul_eq_mul]

/-- Weighted summation functional `x ↦ ∑ u, x u * w u`. -/
def simplexWeightForm {U : Type*} [Fintype U] (w : U → ℝ) : (U → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ u : U, x u * w u
  map_add' _ _ := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]


end Dao.Analysis.Geometry.BaseNorm
