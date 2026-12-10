import Dao.Core.Meta
import Dao.Core.Unfolding
import Dao.Core.Observation
import Dao.Core.Persistence
import Dao.Core.Composition
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Operational Base-Norm Geometry, Real Dissipativity & Euclidean Bounds (`Dao.Analysis.Operational`)

Rank-1 analytic substrate over `Dao.Core.*` and `Mathlib` (`0 sorryAx`, standard axioms only):
1. **Real Ordered Scale (`realOrderedScale`, `realOrderedScaleRightCancellative`,
   `realOrderedScaleInterchange`):** instantiates `Dao.Core.Persistence.OrderedScale ℝ`
   with right cancellation, four-term interchange, and `Finset` sum correspondence.
2. **Base-Norm Spaces & Universal DPI (`BaseNormSpace`, `State`, `PositiveUnitMap`,
   `baseSeminormDpi`):** generating positive cones with nonnegative linear trace functionals,
   intrinsic split base seminorm `baseSeminorm`, normalized distance `baseDist`, convex mixing
   contraction, separation counterexample, Hahn–Banach order-unit duality, simplex `ℓ¹` instance,
   and universal data processing inequality refining `Dao.Core.Composition.dpiScaleComp`.
3. **Willems Dissipativity & Quadratic Small-Gain (`WillemsDissipative`, `CyclicNetwork`,
   `quadraticSmallGain`, `dpiIsZeroSupplyDissipativity`):** real-valued open-system dissipativity
   embedded into `Dao.Core.Persistence.DiscreteDissipative`, arbitrary finite cyclic networks,
   the `2`-component quadratic small-gain theorem with sharp `γ₁ * γ₂ > 1` escape counterexample,
   and equivalence between non-expansive DPI and zero-supply pair dissipativity refining
   `Dao.Core.Persistence.neutralPairInvariant`.
4. **Finite-Dimensional Euclidean Geometry (`eucDot`, `eucSqNorm`, `eucNorm`,
   `orthogonalProjectionTriangleBound`, `welchFrameLowerBound`):** `Fin d → ℝ` inner product
   isometry with `EuclideanSpace ℝ (Fin d)`, orthogonal projection Pythagoras & triangle bounds,
   and the Welch coherence lower bound for `M > d` unit vectors in `Fin d → ℝ`.
-/

namespace Dao.Analysis.Operational

open scoped BigOperators RealInnerProductSpace
open Dao.Core.Unfolding
open Dao.Core.Observation
open Dao.Core.Persistence
open Dao.Core.Composition

universe q u v w z

/-! ## 1. Real Ordered Scale & Core Scale Bridges -/

/-- Canonical real ordered additive scale (`0`, `+`, `≤`) instantiating `OrderedScale ℝ`. -/
@[refines Dao.Core.Persistence.OrderedScale]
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
@[pillar P2 construction, refines Dao.Core.Composition.dpiScaleComp]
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

/-! ## 4. Willems Dissipative Open Systems, Cyclic Networks & Quadratic Small-Gain -/

/-- Discrete-time relational Willems dissipative system over `ℝ`. -/
structure WillemsDissipative (X : Type u) (U : Type v) (Y : Type w) where
  step : X → U → X → Prop
  out : X → U → Y
  storage : X → ℝ
  supplyRate : U → Y → ℝ
  dissipative : ∀ x u x', step x u x' → storage x' - storage x ≤ supplyRate u (out x u)

/-- Construct a `WillemsDissipative` system from a deterministic transition map `next`. -/
def WillemsDissipative.ofDet {X : Type u} {U : Type v} {Y : Type w}
    (next : X → U → X) (out : X → U → Y)
    (storage : X → ℝ) (supplyRate : U → Y → ℝ)
    (hDiss : ∀ x u, storage (next x u) - storage x ≤ supplyRate u (out x u)) :
    WillemsDissipative X U Y where
  step := fun x u x' => x' = next x u
  out := out
  storage := storage
  supplyRate := supplyRate
  dissipative := fun x u x' hstep => by
    subst hstep
    exact hDiss x u

/-- Process induced by restricting a `WillemsDissipative` component to allowed state-input pairs. -/
def WillemsDissipative.toProcess {X : Type u} {U : Type v} {Y : Type w}
    (C : WillemsDissipative X U Y) (allowed : X → U → Prop) : Process X U :=
  ⟨fun x u x' => allowed x u ∧ C.step x u x'⟩

/-- Embed a `WillemsDissipative` system into `Dao.Core.Persistence.DiscreteDissipative`
over `realOrderedScale` with `inRate = supplyRate` and `outRate = 0`. -/
noncomputable def WillemsDissipative.toKernel {X : Type u} {U : Type v} {Y : Type w}
    (C : WillemsDissipative X U Y) :
    DiscreteDissipative ℝ realOrderedScale X U Y where
  step := C.step
  out := C.out
  storage := C.storage
  inRate := C.supplyRate
  outRate := fun _ _ => 0
  dissipative := fun x u x' h => by
    have hd := C.dissipative x u x' h
    show C.storage x' + 0 ≤ C.storage x + C.supplyRate u (C.out x u)
    linarith

theorem WillemsDissipative.storageStepLeOfNonposSupply {X : Type u} {U : Type v} {Y : Type w}
    (C : WillemsDissipative X U Y) {allowed : X → U → Prop}
    (hSupply : ∀ x u, allowed x u → C.supplyRate u (C.out x u) ≤ 0)
    {x x' : X} {u : U} (hstep : (C.toProcess allowed).step x u x') :
    C.storage x' ≤ C.storage x :=
  C.toKernel.storageStepLe (Allowed := allowed) realOrderedScaleRightCancellative hSupply hstep

theorem WillemsDissipative.storageSublevelInvariant {X : Type u} {U : Type v} {Y : Type w}
    (C : WillemsDissipative X U Y) {allowed : X → U → Prop} (R : ℝ)
    (hSupply : ∀ x u, allowed x u → C.supplyRate u (C.out x u) ≤ 0) :
    Invariant (C.toProcess allowed) (fun x => C.storage x ≤ R) :=
  closedIffProcessInvariant.mp
    (neutralPairInvariant C.toKernel (Allowed := allowed) R realOrderedScaleRightCancellative hSupply)

theorem WillemsDissipative.storageTraceLeOfNonposSupply {X : Type u} {U : Type v} {Y : Type w}
    (C : WillemsDissipative X U Y) {allowed : X → U → Prop}
    (hSupply : ∀ x u, allowed x u → C.supplyRate u (C.out x u) ≤ 0) :
    ∀ {x x' : X} {us : List U},
      Trace (C.toProcess allowed) x us x' → C.storage x' ≤ C.storage x :=
  fun h => C.toKernel.storageTraceLe (Allowed := allowed) realOrderedScaleRightCancellative hSupply h

theorem WillemsDissipative.sublevelToViabilityCert {X : Type u} {U : Type v} {Y : Type w}
    (C : WillemsDissipative X U Y) {allowed : X → U → Prop} (R : ℝ) {guard : X → Prop}
    (hSupply : ∀ x u, allowed x u → C.supplyRate u (C.out x u) ≤ 0)
    (hGuard : ∀ x, C.storage x ≤ R → guard x) :
    ViabilityCert (C.toProcess allowed) guard (fun x => C.storage x ≤ R) :=
  ⟨hGuard, C.storageSublevelInvariant R hSupply⟩

theorem WillemsDissipative.sublevelCertifiesKernel {X : Type u} {U : Type v} {Y : Type w}
    (C : WillemsDissipative X U Y) {allowed : X → U → Prop} (R : ℝ) {guard : X → Prop}
    (hSupply : ∀ x u, allowed x u → C.supplyRate u (C.out x u) ≤ 0)
    (hGuard : ∀ x, C.storage x ≤ R → guard x)
    {x : X} (hx : C.storage x ≤ R) :
    ViabilityKernel (C.toProcess allowed) guard x :=
  (C.sublevelToViabilityCert R hSupply hGuard).kernel hx

theorem WillemsDissipative.runDissipationTelescope {X : Type u} {U : Type v} {Y : Type w}
    (C : WillemsDissipative X U Y) {allowed : X → U → Prop}
    (r : Run (C.toProcess allowed)) :
    ∀ n : Nat,
      C.storage (r.state n) - C.storage (r.state 0) ≤
        ∑ k ∈ Finset.range n, C.supplyRate (r.act k) (C.out (r.state k) (r.act k))
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ]
    have ih := C.runDissipationTelescope r n
    have hstep := C.dissipative (r.state n) (r.act n) (r.state (n + 1)) (r.step n).2
    linarith

theorem WillemsDissipative.storageExpDecayRun {X : Type u} {U : Type v} {Y : Type w}
    (C : WillemsDissipative X U Y) {allowed : X → U → Prop} {γ : ℝ}
    (hγ1 : γ ≤ 1)
    (hDecay : ∀ x u, allowed x u → C.supplyRate u (C.out x u) ≤ -γ * C.storage x)
    (r : Run (C.toProcess allowed)) :
    ∀ n : Nat, C.storage (r.state n) ≤ (1 - γ) ^ n * C.storage (r.state 0)
  | 0 => by simp
  | n + 1 => by
    have ih := C.storageExpDecayRun hγ1 hDecay r n
    have hstep := C.dissipative (r.state n) (r.act n) (r.state (n + 1)) (r.step n).2
    have hdec := hDecay (r.state n) (r.act n) (r.step n).1
    have h1 : C.storage (r.state (n + 1)) ≤ (1 - γ) * C.storage (r.state n) := by linarith
    have hOneMinusNonneg : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
    calc C.storage (r.state (n + 1))
        ≤ (1 - γ) * C.storage (r.state n) := h1
      _ ≤ (1 - γ) * ((1 - γ) ^ n * C.storage (r.state 0)) :=
          mul_le_mul_of_nonneg_left ih hOneMinusNonneg
      _ = (1 - γ) ^ (n + 1) * C.storage (r.state 0) := by
          rw [pow_succ']
          ring

/-- Finite cyclic interconnection of `WillemsDissipative` components with neutral weighted supply. -/
structure CyclicNetwork (ι : Type q) [Fintype ι] where
  X : ι → Type u
  U : ι → Type v
  Y : ι → Type w
  comp : ∀ i, WillemsDissipative (X i) (U i) (Y i)
  allowed : (∀ i, X i) → (∀ i, U i) → Prop
  weight : ι → ℝ
  weightNonneg : ∀ i, 0 ≤ weight i
  neutralSupply : ∀ x u, allowed x u →
    ∑ i : ι, weight i * (comp i).supplyRate (u i) ((comp i).out (x i) (u i)) ≤ 0

/-- Weighted aggregate storage function of a `CyclicNetwork`. -/
noncomputable def CyclicNetwork.totalStorage {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) (x : ∀ i, N.X i) : ℝ :=
  ∑ i : ι, N.weight i * (N.comp i).storage (x i)

/-- Embed a `CyclicNetwork` as a `Dao.Core.Persistence.Network` over `realOrderedScale`. -/
noncomputable def CyclicNetwork.toKernel {ι : Type q} [Fintype ι] (N : CyclicNetwork ι) :
    Network ℝ realOrderedScale ι (∀ i, N.X i) (∀ i, N.U i) :=
  Network.ofFamily Finset.univ.toList
    (fun i => (N.comp i).toKernel) (fun i => realWeight (N.weight i) (N.weightNonneg i))

/-- Coupled transition process of a `CyclicNetwork`. -/
def CyclicNetwork.networkProcess {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) : Process (∀ i, N.X i) (∀ i, N.U i) :=
  ⟨fun x u x' => N.allowed x u ∧ ∀ i, (N.comp i).step (x i) (u i) (x' i)⟩

theorem CyclicNetwork.totalStorageStepDissipative {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) {x x' : ∀ i, N.X i} {u : ∀ i, N.U i}
    (hComp : ∀ i, (N.comp i).step (x i) (u i) (x' i)) :
    N.totalStorage x' - N.totalStorage x ≤
      ∑ i : ι, N.weight i * (N.comp i).supplyRate (u i) ((N.comp i).out (x i) (u i)) := by
  have h := N.toKernel.pooledLe realOrderedScaleInterchange (x := x) (x' := x') (u := u) hComp
  have h' : (∑ i : ι, N.weight i * (N.comp i).storage (x' i)) + (∑ i : ι, N.weight i * (0 : ℝ)) ≤
      (∑ i : ι, N.weight i * (N.comp i).storage (x i)) +
        ∑ i : ι, N.weight i * (N.comp i).supplyRate (u i) ((N.comp i).out (x i) (u i)) := by
    rw [← realOrderedScaleSumUniv, ← realOrderedScaleSumUniv,
      ← realOrderedScaleSumUniv, ← realOrderedScaleSumUniv]
    exact h
  have hz : (∑ i : ι, N.weight i * (0 : ℝ)) = 0 := by simp
  unfold CyclicNetwork.totalStorage
  linarith

/-- Compositional closure: a `CyclicNetwork` induces a `WillemsDissipative` system. -/
noncomputable def CyclicNetwork.toWillemsDissipative {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) :
    WillemsDissipative (∀ i, N.X i) (∀ i, N.U i) (∀ i, N.Y i) where
  step := fun x u x' => N.allowed x u ∧ ∀ i, (N.comp i).step (x i) (u i) (x' i)
  out := fun x u i => (N.comp i).out (x i) (u i)
  storage := N.totalStorage
  supplyRate := fun u y => ∑ i : ι, N.weight i * (N.comp i).supplyRate (u i) (y i)
  dissipative := fun _ _ _ hstep => N.totalStorageStepDissipative hstep.2

theorem CyclicNetwork.totalStorageStepLe {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) {x x' : ∀ i, N.X i} {u : ∀ i, N.U i}
    (hstep : N.networkProcess.step x u x') :
    N.totalStorage x' ≤ N.totalStorage x :=
  N.toWillemsDissipative.storageStepLeOfNonposSupply (allowed := N.allowed) N.neutralSupply
    ⟨hstep.1, hstep⟩

theorem CyclicNetwork.sublevelInvariant {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) (R : ℝ) :
    Invariant N.networkProcess (fun x => N.totalStorage x ≤ R) :=
  fun _ _ _ hstep hx => le_trans (N.totalStorageStepLe hstep) hx

theorem CyclicNetwork.sublevelToViabilityCert {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) (R : ℝ) {guard : (∀ i, N.X i) → Prop}
    (hGuard : ∀ x, N.totalStorage x ≤ R → guard x) :
    ViabilityCert N.networkProcess guard (fun x => N.totalStorage x ≤ R) :=
  ⟨hGuard, N.sublevelInvariant R⟩

theorem CyclicNetwork.sublevelCertifiesKernel {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) (R : ℝ) {guard : (∀ i, N.X i) → Prop}
    (hGuard : ∀ x, N.totalStorage x ≤ R → guard x)
    {x : ∀ i, N.X i} (hx : N.totalStorage x ≤ R) :
    ViabilityKernel N.networkProcess guard x :=
  (N.sublevelToViabilityCert R hGuard).kernel hx

theorem CyclicNetwork.totalStorageTraceLe {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) :
    ∀ {x x' : ∀ i, N.X i} {us : List (∀ i, N.U i)},
      Trace N.networkProcess x us x' → N.totalStorage x' ≤ N.totalStorage x
  | _, _, [], .nil _ => le_rfl
  | _, _, _ :: _, .cons hstep rest =>
    le_trans (N.totalStorageTraceLe rest) (N.totalStorageStepLe hstep)

theorem CyclicNetwork.runTotalStorageLe {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) (r : Run N.networkProcess) :
    ∀ n : Nat, N.totalStorage (r.state n) ≤ N.totalStorage (r.state 0)
  | 0 => le_rfl
  | n + 1 => le_trans (N.totalStorageStepLe (r.step n)) (N.runTotalStorageLe r n)

theorem CyclicNetwork.runStaysViable {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) (R : ℝ) {guard : (∀ i, N.X i) → Prop}
    (hGuard : ∀ x, N.totalStorage x ≤ R → guard x)
    (r : Run N.networkProcess) (hStart : N.totalStorage (r.state 0) ≤ R) :
    ∀ n : Nat, guard (r.state n) :=
  (N.sublevelCertifiesKernel R hGuard hStart).run r

/-- Division-free strictly positive small-gain Lyapunov weight `(1 + γ₁^2) / (1 + γ₂^2)`. -/
noncomputable def smallGainWeight (γ₁ γ₂ : ℝ) : ℝ :=
  (1 + γ₁ ^ 2) / (1 + γ₂ ^ 2)

theorem smallGainWeightPos (γ₁ γ₂ : ℝ) : 0 < smallGainWeight γ₁ γ₂ := by
  unfold smallGainWeight
  positivity

theorem smallGainWeightNonneg (γ₁ γ₂ : ℝ) : 0 ≤ smallGainWeight γ₁ γ₂ :=
  le_of_lt (smallGainWeightPos γ₁ γ₂)

theorem quadraticSmallGainSupplyEq (γ₁ γ₂ y₁ y₂ : ℝ) :
    1 * (γ₁ ^ 2 * y₂ ^ 2 - y₁ ^ 2) +
      smallGainWeight γ₁ γ₂ * (γ₂ ^ 2 * y₁ ^ 2 - y₂ ^ 2) =
    -((1 - (γ₁ * γ₂) ^ 2) / (1 + γ₂ ^ 2)) * (y₁ ^ 2 + y₂ ^ 2) := by
  unfold smallGainWeight
  have hden : (1 + γ₂ ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [hden]
  ring

theorem quadraticSmallGainSupplyLeZero {γ₁ γ₂ y₁ y₂ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ ≤ 1) :
    1 * (γ₁ ^ 2 * y₂ ^ 2 - y₁ ^ 2) +
      smallGainWeight γ₁ γ₂ * (γ₂ ^ 2 * y₁ ^ 2 - y₂ ^ 2) ≤ 0 := by
  rw [quadraticSmallGainSupplyEq]
  have hProdNonneg : 0 ≤ γ₁ * γ₂ := mul_nonneg hγ₁ hγ₂
  have hSq : (γ₁ * γ₂) ^ 2 ≤ 1 := by nlinarith
  have hMargin : 0 ≤ 1 - (γ₁ * γ₂) ^ 2 := sub_nonneg.mpr hSq
  have hDen : 0 < 1 + γ₂ ^ 2 := by positivity
  have hNorm : 0 ≤ y₁ ^ 2 + y₂ ^ 2 := by positivity
  have hCoeff : 0 ≤ (1 - (γ₁ * γ₂) ^ 2) / (1 + γ₂ ^ 2) := div_nonneg hMargin (le_of_lt hDen)
  nlinarith

theorem quadraticSmallGainSupplyLtZero {γ₁ γ₂ y₁ y₂ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ < 1)
    (hNe : (y₁, y₂) ≠ (0, 0)) :
    1 * (γ₁ ^ 2 * y₂ ^ 2 - y₁ ^ 2) +
      smallGainWeight γ₁ γ₂ * (γ₂ ^ 2 * y₁ ^ 2 - y₂ ^ 2) < 0 := by
  rw [quadraticSmallGainSupplyEq]
  have hProdNonneg : 0 ≤ γ₁ * γ₂ := mul_nonneg hγ₁ hγ₂
  have hSq : (γ₁ * γ₂) ^ 2 < 1 := by nlinarith
  have hMargin : 0 < 1 - (γ₁ * γ₂) ^ 2 := sub_pos.mpr hSq
  have hDen : 0 < 1 + γ₂ ^ 2 := by positivity
  have hNorm : 0 < y₁ ^ 2 + y₂ ^ 2 := by
    by_cases h1 : y₁ = 0
    · have h2 : y₂ ≠ 0 := fun h2 => hNe (Prod.ext h1 h2)
      have h2pos : 0 < y₂ ^ 2 := sq_pos_of_ne_zero h2
      nlinarith
    · have h1pos : 0 < y₁ ^ 2 := sq_pos_of_ne_zero h1
      have h2nonneg : 0 ≤ y₂ ^ 2 := sq_nonneg y₂
      linarith
  have hCoeff : 0 < (1 - (γ₁ * γ₂) ^ 2) / (1 + γ₂ ^ 2) := div_pos hMargin hDen
  nlinarith

/-- Cross-feedback wiring predicate `u₁ = C₂.out x₂ u₂ ∧ u₂ = C₁.out x₁ u₁`. -/
def crossFeedbackAllowed {X₁ X₂ : Type u}
    (C₁ : WillemsDissipative X₁ ℝ ℝ) (C₂ : WillemsDissipative X₂ ℝ ℝ)
    (x : X₁ × X₂) (u : ℝ × ℝ) : Prop :=
  u.1 = C₂.out x.2 u.2 ∧ u.2 = C₁.out x.1 u.1

/-- Closed-loop transition process for two components in cyclic cross-feedback. -/
def crossFeedbackProcess {X₁ X₂ : Type u}
    (C₁ : WillemsDissipative X₁ ℝ ℝ) (C₂ : WillemsDissipative X₂ ℝ ℝ) :
    Process (X₁ × X₂) (ℝ × ℝ) :=
  ⟨fun x u x' =>
    crossFeedbackAllowed C₁ C₂ x u ∧
    C₁.step x.1 u.1 x'.1 ∧ C₂.step x.2 u.2 x'.2⟩

/-- Weighted small-gain storage `V₁(x₁) + smallGainWeight γ₁ γ₂ * V₂(x₂)`. -/
noncomputable abbrev smallGainStorage {X₁ X₂ : Type u}
    (C₁ : WillemsDissipative X₁ ℝ ℝ) (C₂ : WillemsDissipative X₂ ℝ ℝ)
    (γ₁ γ₂ : ℝ) (x : X₁ × X₂) : ℝ :=
  C₁.storage x.1 + smallGainWeight γ₁ γ₂ * C₂.storage x.2

def pairToBool {X₁ X₂ : Type u} (x : X₁ × X₂) (b : Bool) : Bool.casesOn b X₁ X₂ :=
  Bool.casesOn b x.1 x.2

def pairToBoolFun {A : Type v} (u : A × A) (b : Bool) : A :=
  Bool.casesOn b u.1 u.2

/-- 2-component quadratic small-gain feedback loop as a `CyclicNetwork Bool`. -/
noncomputable def smallGainNetwork {X₁ X₂ : Type u}
    (C₁ : WillemsDissipative X₁ ℝ ℝ) (C₂ : WillemsDissipative X₂ ℝ ℝ)
    (γ₁ γ₂ : ℝ)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ ≤ 1)
    (hSup₁ : ∀ u y, C₁.supplyRate u y ≤ γ₁ ^ 2 * u ^ 2 - y ^ 2)
    (hSup₂ : ∀ u y, C₂.supplyRate u y ≤ γ₂ ^ 2 * u ^ 2 - y ^ 2) :
    CyclicNetwork Bool where
  X := fun b => Bool.casesOn b X₁ X₂
  U := fun _ => ℝ
  Y := fun _ => ℝ
  comp := fun b => Bool.casesOn b C₁ C₂
  allowed := fun x u =>
    u false = C₂.out (x true) (u true) ∧ u true = C₁.out (x false) (u false)
  weight := fun b => if b then smallGainWeight γ₁ γ₂ else 1
  weightNonneg := fun b => by
    cases b
    · exact zero_le_one
    · exact smallGainWeightNonneg γ₁ γ₂
  neutralSupply := fun x u hAllow => by
    rw [Fintype.sum_bool, add_comm]
    change 1 * C₁.supplyRate (u false) (C₁.out (x false) (u false)) +
        smallGainWeight γ₁ γ₂ * C₂.supplyRate (u true) (C₂.out (x true) (u true)) ≤ 0
    set y₁ := C₁.out (x false) (u false)
    set y₂ := C₂.out (x true) (u true)
    have h1 : C₁.supplyRate (u false) y₁ ≤ γ₁ ^ 2 * y₂ ^ 2 - y₁ ^ 2 := by
      calc C₁.supplyRate (u false) y₁
          ≤ γ₁ ^ 2 * (u false) ^ 2 - y₁ ^ 2 := hSup₁ (u false) y₁
        _ = γ₁ ^ 2 * y₂ ^ 2 - y₁ ^ 2 := by rw [hAllow.1]
    have h2 : C₂.supplyRate (u true) y₂ ≤ γ₂ ^ 2 * y₁ ^ 2 - y₂ ^ 2 := by
      calc C₂.supplyRate (u true) y₂
          ≤ γ₂ ^ 2 * (u true) ^ 2 - y₂ ^ 2 := hSup₂ (u true) y₂
        _ = γ₂ ^ 2 * y₁ ^ 2 - y₂ ^ 2 := by rw [hAllow.2]
    have hw := smallGainWeightNonneg γ₁ γ₂
    have hmul2 := mul_le_mul_of_nonneg_left h2 hw
    have hcancel := quadraticSmallGainSupplyLeZero (y₁ := y₁) (y₂ := y₂) hγ₁ hγ₂ hProd
    linarith

theorem smallGainNetworkTotalStorageEq {X₁ X₂ : Type u}
    (C₁ : WillemsDissipative X₁ ℝ ℝ) (C₂ : WillemsDissipative X₂ ℝ ℝ)
    (γ₁ γ₂ : ℝ)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ ≤ 1)
    (hSup₁ : ∀ u y, C₁.supplyRate u y ≤ γ₁ ^ 2 * u ^ 2 - y ^ 2)
    (hSup₂ : ∀ u y, C₂.supplyRate u y ≤ γ₂ ^ 2 * u ^ 2 - y ^ 2)
    (z : ∀ b : Bool, (smallGainNetwork C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂).X b) :
    (smallGainNetwork C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂).totalStorage z =
      smallGainStorage C₁ C₂ γ₁ γ₂ (z false, z true) := by
  unfold CyclicNetwork.totalStorage
  rw [Fintype.sum_bool, add_comm]
  change 1 * C₁.storage (z false) + smallGainWeight γ₁ γ₂ * C₂.storage (z true) =
    C₁.storage (z false) + smallGainWeight γ₁ γ₂ * C₂.storage (z true)
  ring

theorem crossFeedbackReachToSmallGainNetwork {X₁ X₂ : Type u}
    (C₁ : WillemsDissipative X₁ ℝ ℝ) (C₂ : WillemsDissipative X₂ ℝ ℝ)
    (γ₁ γ₂ : ℝ)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ ≤ 1)
    (hSup₁ : ∀ u y, C₁.supplyRate u y ≤ γ₁ ^ 2 * u ^ 2 - y ^ 2)
    (hSup₂ : ∀ u y, C₂.supplyRate u y ≤ γ₂ ^ 2 * u ^ 2 - y ^ 2)
    {x x' : X₁ × X₂} (hReach : Reach (crossFeedbackProcess C₁ C₂) x x') :
    Reach (smallGainNetwork C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂).networkProcess
      (pairToBool x) (pairToBool x') := by
  rcases hReach with ⟨us, htr⟩
  induction htr with
  | nil s => exact Reach.refl _ (pairToBool s)
  | @cons _ _ _ u _ hstep _ ih =>
    refine Reach.trans (Reach.ofStep (a := pairToBoolFun u) ?_) ih
    exact ⟨hstep.1, fun b => by cases b; exact hstep.2.1; exact hstep.2.2⟩

theorem quadraticSmallGainStepLe {X₁ X₂ : Type u}
    (C₁ : WillemsDissipative X₁ ℝ ℝ) (C₂ : WillemsDissipative X₂ ℝ ℝ)
    (γ₁ γ₂ : ℝ)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ ≤ 1)
    (hSup₁ : ∀ u y, C₁.supplyRate u y ≤ γ₁ ^ 2 * u ^ 2 - y ^ 2)
    (hSup₂ : ∀ u y, C₂.supplyRate u y ≤ γ₂ ^ 2 * u ^ 2 - y ^ 2)
    {x x' : X₁ × X₂} {u : ℝ × ℝ}
    (hstep : (crossFeedbackProcess C₁ C₂).step x u x') :
    smallGainStorage C₁ C₂ γ₁ γ₂ x' ≤ smallGainStorage C₁ C₂ γ₁ γ₂ x := by
  have h1 := smallGainNetworkTotalStorageEq C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂ (pairToBool x')
  have h2 := smallGainNetworkTotalStorageEq C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂ (pairToBool x)
  have hle := (smallGainNetwork C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂).totalStorageStepLe
    (x := pairToBool x) (x' := pairToBool x') (u := pairToBoolFun u)
    ⟨hstep.1, fun b => by cases b; exact hstep.2.1; exact hstep.2.2⟩
  exact h1 ▸ h2 ▸ hle

/-- **2-Component Quadratic Small-Gain Theorem:**
under `0 ≤ γ₁`, `0 ≤ γ₂`, and `γ₁ * γ₂ ≤ 1`, any sublevel of `smallGainStorage` is an
invariant of `crossFeedbackProcess C₁ C₂`, induces a `ViabilityCert`, and certifies both
`ViabilityKernel` and `Gfp` viability. -/
theorem quadraticSmallGain {X₁ X₂ : Type u}
    (C₁ : WillemsDissipative X₁ ℝ ℝ) (C₂ : WillemsDissipative X₂ ℝ ℝ)
    (γ₁ γ₂ R : ℝ)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ ≤ 1)
    (hSup₁ : ∀ u y, C₁.supplyRate u y ≤ γ₁ ^ 2 * u ^ 2 - y ^ 2)
    (hSup₂ : ∀ u y, C₂.supplyRate u y ≤ γ₂ ^ 2 * u ^ 2 - y ^ 2)
    {guard : X₁ × X₂ → Prop}
    (hGuard : ∀ x, smallGainStorage C₁ C₂ γ₁ γ₂ x ≤ R → guard x)
    {x : X₁ × X₂} (hx : smallGainStorage C₁ C₂ γ₁ γ₂ x ≤ R) :
    Invariant (crossFeedbackProcess C₁ C₂) (fun z => smallGainStorage C₁ C₂ γ₁ γ₂ z ≤ R) ∧
    ViabilityCert (crossFeedbackProcess C₁ C₂) guard (fun z => smallGainStorage C₁ C₂ γ₁ γ₂ z ≤ R) ∧
    ViabilityKernel (crossFeedbackProcess C₁ C₂) guard x ∧
    Gfp (guardBoxOp (stepRel (crossFeedbackProcess C₁ C₂)) guard) x := by
  have hInv : Invariant (crossFeedbackProcess C₁ C₂)
      (fun z => smallGainStorage C₁ C₂ γ₁ γ₂ z ≤ R) :=
    fun _ _ _ hstep hz =>
      le_trans (quadraticSmallGainStepLe C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂ hstep) hz
  have hCert : ViabilityCert (crossFeedbackProcess C₁ C₂) guard
      (fun z => smallGainStorage C₁ C₂ γ₁ γ₂ z ≤ R) :=
    ⟨hGuard, hInv⟩
  have hKern : ViabilityKernel (crossFeedbackProcess C₁ C₂) guard x :=
    hCert.kernel hx
  exact ⟨hInv, hCert, hKern, kernelIffGfp.mp hKern⟩

/-- Parametric dissipative linear component with exact `L²`-gain `γ`. -/
noncomputable def gainComp (γ : ℝ) : WillemsDissipative ℝ ℝ ℝ :=
  WillemsDissipative.ofDet
    (fun _ u => γ * u)
    (fun x _ => x)
    (fun x => x ^ 2)
    (fun u y => γ ^ 2 * u ^ 2 - y ^ 2)
    (fun x u => by ring_nf; exact le_rfl)

noncomputable def gainLoopStep (γ₁ γ₂ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (γ₁ * x.2, γ₂ * x.1)

noncomputable def gainLoopState (γ₁ γ₂ : ℝ) (x₀ : ℝ × ℝ) (n : Nat) : ℝ × ℝ :=
  iterMap (gainLoopStep γ₁ γ₂) n x₀

noncomputable def gainLoopRun (γ₁ γ₂ : ℝ) (x₀ : ℝ × ℝ) :
    Run (crossFeedbackProcess (gainComp γ₁) (gainComp γ₂)) where
  state := gainLoopState γ₁ γ₂ x₀
  act := fun n => ((gainLoopState γ₁ γ₂ x₀ n).2, (gainLoopState γ₁ γ₂ x₀ n).1)
  step := fun n =>
    ⟨⟨rfl, rfl⟩,
     by
       change (iterMap (gainLoopStep γ₁ γ₂) (n + 1) x₀).1 =
         γ₁ * (iterMap (gainLoopStep γ₁ γ₂) n x₀).2
       rw [iterMapSuccApply]
       rfl,
     by
       change (iterMap (gainLoopStep γ₁ γ₂) (n + 1) x₀).2 =
         γ₂ * (iterMap (gainLoopStep γ₁ γ₂) n x₀).1
       rw [iterMapSuccApply]
       rfl⟩

theorem gainLoopStateTwoMul (γ₁ γ₂ : ℝ) (x₀ : ℝ × ℝ) :
    ∀ k : Nat, gainLoopState γ₁ γ₂ x₀ (2 * k) = ((γ₁ * γ₂) ^ k * x₀.1, (γ₁ * γ₂) ^ k * x₀.2)
  | 0 => by simp [gainLoopState, iterMap]
  | k + 1 => by
    have hidx : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hidx, gainLoopState, iterMapSuccApply, iterMapSuccApply]
    change gainLoopStep γ₁ γ₂ (gainLoopStep γ₁ γ₂ (gainLoopState γ₁ γ₂ x₀ (2 * k))) = _
    rw [gainLoopStateTwoMul γ₁ γ₂ x₀ k]
    simp only [gainLoopStep, pow_succ]
    ext <;> ring

theorem oneAddMulLePowReal {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ k : Nat, 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k
  | 0 => by norm_num
  | k + 1 => by
    have ih := oneAddMulLePowReal hδ k
    have hmul : (1 + (k : ℝ) * δ) * (1 + δ) ≤ (1 + δ) ^ k * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 0 ≤ (k : ℝ) * δ ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg δ)
    push_cast
    rw [pow_succ]
    linarith

/-- Sharpness of `quadraticSmallGain`: whenever `1 < γ₁ * γ₂` (`γ₁, γ₂ > 0`), any nonzero
initial state `x₀` escapes every finite positive-weighted storage sublevel `R`. -/
theorem smallGainGtOneEscapes
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hProd : 1 < γ₁ * γ₂)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ≠ (0, 0))
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (R : ℝ) :
    (∃ k : Nat,
      Reach (crossFeedbackProcess (gainComp γ₁) (gainComp γ₂)) x₀
        ((gainLoopRun γ₁ γ₂ x₀).state (2 * k)) ∧
      R < w₁ * (gainComp γ₁).storage ((gainLoopRun γ₁ γ₂ x₀).state (2 * k)).1 +
          w₂ * (gainComp γ₂).storage ((gainLoopRun γ₁ γ₂ x₀).state (2 * k)).2) ∧
    ¬ ViabilityKernel (crossFeedbackProcess (gainComp γ₁) (gainComp γ₂))
        (fun x => w₁ * (gainComp γ₁).storage x.1 + w₂ * (gainComp γ₂).storage x.2 ≤ R) x₀ := by
  have hE₀ : 0 < w₁ * x₀.1 ^ 2 + w₂ * x₀.2 ^ 2 := by
    by_cases h1 : x₀.1 = 0
    · have h2 : x₀.2 ≠ 0 := fun h2 => hx₀ (Prod.ext h1 h2)
      have h2pos : 0 < x₀.2 ^ 2 := sq_pos_of_ne_zero h2
      have h1nonneg : 0 ≤ w₁ * x₀.1 ^ 2 := mul_nonneg (le_of_lt hw₁) (sq_nonneg x₀.1)
      nlinarith
    · have h1pos : 0 < x₀.1 ^ 2 := sq_pos_of_ne_zero h1
      have h2nonneg : 0 ≤ w₂ * x₀.2 ^ 2 := mul_nonneg (le_of_lt hw₂) (sq_nonneg x₀.2)
      nlinarith
  have hSq : 1 < (γ₁ * γ₂) ^ 2 := calc
    (1 : ℝ) < γ₁ * γ₂ := hProd
    _ = 1 * (γ₁ * γ₂) := (one_mul _).symm
    _ < (γ₁ * γ₂) * (γ₁ * γ₂) := mul_lt_mul_of_pos_right hProd (mul_pos hγ₁ hγ₂)
    _ = (γ₁ * γ₂) ^ 2 := (sq _).symm
  set δ : ℝ := (γ₁ * γ₂) ^ 2 - 1
  have hδ : 0 < δ := sub_pos.mpr hSq
  obtain ⟨k, hk⟩ := exists_nat_gt ((R / (w₁ * x₀.1 ^ 2 + w₂ * x₀.2 ^ 2)) / δ)
  have hBern : 1 + (k : ℝ) * δ ≤ ((γ₁ * γ₂) ^ 2) ^ k := by
    have h := oneAddMulLePowReal (le_of_lt hδ) k
    have h1 : 1 + δ = (γ₁ * γ₂) ^ 2 := by ring
    rwa [h1] at h
  have hLtPow : R / (w₁ * x₀.1 ^ 2 + w₂ * x₀.2 ^ 2) < ((γ₁ * γ₂) ^ 2) ^ k := by
    have hk' := (div_lt_iff₀ hδ).mp hk
    linarith
  have hRlt : R < ((γ₁ * γ₂) ^ 2) ^ k * (w₁ * x₀.1 ^ 2 + w₂ * x₀.2 ^ 2) :=
    (div_lt_iff₀ hE₀).mp hLtPow
  have hVal : w₁ * (gainComp γ₁).storage ((gainLoopRun γ₁ γ₂ x₀).state (2 * k)).1 +
      w₂ * (gainComp γ₂).storage ((gainLoopRun γ₁ γ₂ x₀).state (2 * k)).2 =
      ((γ₁ * γ₂) ^ 2) ^ k * (w₁ * x₀.1 ^ 2 + w₂ * x₀.2 ^ 2) := by
    change w₁ * ((gainLoopState γ₁ γ₂ x₀ (2 * k)).1) ^ 2 +
        w₂ * ((gainLoopState γ₁ γ₂ x₀ (2 * k)).2) ^ 2 = _
    rw [gainLoopStateTwoMul γ₁ γ₂ x₀ k]
    have hpow : ((γ₁ * γ₂) ^ k) ^ 2 = ((γ₁ * γ₂) ^ 2) ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul]
    calc w₁ * ((γ₁ * γ₂) ^ k * x₀.1) ^ 2 + w₂ * ((γ₁ * γ₂) ^ k * x₀.2) ^ 2
        = ((γ₁ * γ₂) ^ k) ^ 2 * (w₁ * x₀.1 ^ 2 + w₂ * x₀.2 ^ 2) := by ring
      _ = ((γ₁ * γ₂) ^ 2) ^ k * (w₁ * x₀.1 ^ 2 + w₂ * x₀.2 ^ 2) := by rw [hpow]
  have hReach : Reach (crossFeedbackProcess (gainComp γ₁) (gainComp γ₂)) x₀
      ((gainLoopRun γ₁ γ₂ x₀).state (2 * k)) :=
    Nat.zero_add (2 * k) ▸ (gainLoopRun γ₁ γ₂ x₀).reach 0 (2 * k)
  have hGt : R < w₁ * (gainComp γ₁).storage ((gainLoopRun γ₁ γ₂ x₀).state (2 * k)).1 +
      w₂ * (gainComp γ₂).storage ((gainLoopRun γ₁ γ₂ x₀).state (2 * k)).2 := by
    linarith
  exact ⟨⟨k, hReach, hGt⟩, fun hKern => by linarith [hKern _ hReach]⟩

/-! ### DPI as Zero-Supply Dissipativity -/

def pairStep {S : Type u} {U : Type v} (f : U → S → S) (p : S × S) (u : U) : S × S :=
  (f u p.1, f u p.2)

def allInputs {X : Type u} {U : Type v} : X → U → Prop :=
  fun _ _ => True

/-- The pair Willems system of a family of `IsScaleDPI` self-maps with zero supply rate. -/
noncomputable def pairSystem {S : Type u} {U : Type v} (dS : QuasiDist realOrderedScale S)
    (f : U → S → S) (hf : ∀ u, IsScaleDPI dS dS (f u)) :
    WillemsDissipative (S × S) U Unit :=
  WillemsDissipative.ofDet (pairStep f) (fun _ _ => ()) (fun p => dS.d p.1 p.2) (fun _ _ => 0)
    (fun p u => sub_nonpos.mpr (hf u p.1 p.2))

/-- Pair system induced by a family of `PositiveUnitMap` endomorphisms on `BaseNormSpace V`. -/
noncomputable def mapPairSystem {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} {U : Type v} (Φ : U → PositiveUnitMap B B) :
    WillemsDissipative (V × V) U Unit :=
  pairSystem B.toQuasiDist (fun u => (Φ u).map) (fun u => baseDistVecDpi (Φ u))

/-- **Data-Processing Inequality as Zero-Supply Dissipativity (P2 construction):**
every family of positive unit endomorphisms forms a zero-supply `WillemsDissipative` pair system
whose `ε`-distance sublevels are closed under `neutralPairInvariant`. -/
@[pillar P2 construction, refines Dao.Core.Persistence.neutralPairInvariant]
theorem dpiIsZeroSupplyDissipativity {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} {U : Type v} (Φ : U → PositiveUnitMap B B) :
    ∃ C : WillemsDissipative (V × V) U Unit,
      (∀ p u p', C.step p u p' ↔ p' = ((Φ u).map p.1, (Φ u).map p.2)) ∧
      (∀ p, C.storage p = B.baseDist p.1 p.2) ∧
      (∀ u y, C.supplyRate u y = 0) ∧
      (∀ ε : ℝ, Closed (stepRel (C.toProcess allInputs)) (fun q => B.baseDist q.1 q.2 ≤ ε)) :=
  ⟨mapPairSystem Φ,
   fun _ _ _ => Iff.rfl,
   fun _ => rfl,
   fun _ _ => rfl,
   fun ε => neutralPairInvariant (mapPairSystem Φ).toKernel (Allowed := allInputs) ε
     realOrderedScaleRightCancellative (fun _ _ _ => le_rfl)⟩

/-- Converse equivalence: zero-supply dissipativity of the pair system is exact `IsScaleDPI`. -/
theorem pairDissipativeIffNonExpansive {S : Type u} {U : Type v}
    (dS : QuasiDist realOrderedScale S) (f : U → S → S) :
    (∃ C : WillemsDissipative (S × S) U Unit,
      (∀ p u p', C.step p u p' ↔ p' = pairStep f p u) ∧
      (∀ p, C.storage p = dS.d p.1 p.2) ∧
      (∀ u y, C.supplyRate u y = 0)) ↔
    ∀ u, IsScaleDPI dS dS (f u) := by
  constructor
  · rintro ⟨C, hstep, hstor, hsup⟩ u x y
    have h := C.dissipative (x, y) u (pairStep f (x, y) u) ((hstep _ _ _).mpr rfl)
    rw [hstor, hstor, hsup] at h
    exact sub_nonpos.mp h
  · intro hf
    exact ⟨pairSystem dS f hf, fun _ _ _ => Iff.rfl, fun _ => rfl, fun _ _ => rfl⟩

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
`(|c| - δ)² ≤ ‖v‖₂² - ‖P v‖₂²` whenever `‖P u‖₂ ≤ δ ≤ |c|`, and exact `c²` drop when `P u = 0`. -/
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
Combining the four explicit physical boundary hypotheses (hyperbolic Cauchy well-posedness `t = 1`,
Ehrenfest bound-state stability `d ≤ 3`, non-planar multi-channel routing `3 ≤ d`, and odd-dimension
strong Huygens wake-free signaling `Odd d`) uniquely pins `(d, t) = (3, 1)` and satisfies the strict
interior minimum regime of `ehrenfestRadialStabilityDichotomy`. Note: derivation of initial low
entropy (Past Hypothesis) or quantum-gravity manifold emergence remains strictly `[open]`. -/
@[pillar P2 construction]
theorem conditionalSpacetimeWindow3Plus1 (d t : ℕ) :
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
refines `Dao.Analysis.Operational.welchFrameLowerBound`):**
In `d`-dimensional Euclidean space (`1 ≤ d`), at most `d` unit states can support pairwise orthogonal
distinguishable records (`M ≤ d`). -/
@[pillar P1 obstruction, refines Dao.Analysis.Operational.welchFrameLowerBound]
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
1. **Symmetric Orthogonal-Mode Bessel Bound:** If a unit vector `s : Fin d → ℝ` (`eucSqNorm s = 1`)
   overlaps equally (`eucDot s (e k) = x`) with `K` orthonormal fragment modes `e : Fin K → Fin d → ℝ`,
   then `(K : ℝ) * x ^ 2 ≤ 1`;
2. **Explicit `1 / √K` Decay:** For every `ε > 0`, sufficiently large redundancy `K` forces
   `1 / Real.sqrt K < ε`;
3. **Unlimited Redundant Broadcast Forces Commuting Pointer States:** If `∀ K ≥ 1, K * x ^ 2 ≤ 1`,
   then off-diagonal coherence vanishes strictly (`x = 0`). -/
@[pillar P2 construction]
theorem broadcastRedundancyCoherenceDecay :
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

end Dao.Analysis.Operational
