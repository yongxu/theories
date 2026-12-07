import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting
import Becoming.FinitePrefixFirewall
import Becoming.Viability
import CFP9DiscreteGaugeGravity.DynamicCausalSets
import CausalMetricEquivalence.CausalOrderToConformalMetric
import CausalMetricEquivalence.GeodesicAndEquivalencePrinciple

/-!
# Causal Dimension, No-Signaling, and Open-Future Viability (`CausalMetricEquivalence.CausalDimensionAndNoSignaling`)

Pure `0`-axiom `[]`, `Init`-only `L1` module extending `Becoming.Kernel.Modal`,
`Becoming.Kernel.FiniteCounting`, `Becoming.FinitePrefixFirewall`, `Becoming.Viability`,
and `CFP9DiscreteGaugeGravity.DynamicCausalSets`.

Formalizes:
1. **Spacelike separation & no-signaling (`spacelike_no_causal_path`, `spacelike_cannot_influence`):**
   Spacelike-incomparable events `x, y` have no `CausalChain` in either direction, their
   causal future `J⁺(y)` and causal past `J⁻(x)` are disjoint, interventions supported on
   `J⁺(y)` cannot alter readings in `J⁻(x)`, and local causal updates at `x` and `y` commute
   pointwise.
2. **Myrheim–Meyer causal dimension separation (`dimension_split_1d_2d_3d`):**
   Constructive comparable-pair counts `comparablePairs` (`C₂`) on equal-size (`size = 8`,
   `totalPairs = 28`) 1D chain (`C₂ = 28`), 2D causal grid (`C₂ = 22`), and 3D causal cube
   (`C₂ = 19`) witnesses separating ordering fractions by exact `Nat` cross-multiplication
   (`19 * 28 < 22 * 28 < 28 * 28`) and refuting any `CausalIso` between them (`0` axioms).
3. **Viability `Gfp` & Open-Future (`SeqGrowthStep`) bridges (`geodesic_persists_in_viability_kernel`,
   `seqGrowth_open_future_unbounded`):**
   Every Rideout–Sorkin `SeqGrowthStep` leaves `alexandrovInterval`, `properTime`, and
   `IsInertialGeodesic` on existing pairs `(x, y)` invariant (`Becoming.Viability.Kernel` /
   `Modal.Gfp`), while `seqGrowthProcess` preserves an unbounded `OpenFuture` (`Reach` into
   arbitrarily large future causal extensions).
-/

namespace CausalMetricEquivalence

open Becoming
open Becoming.Kernel.Modal
open CFP9DiscreteGaugeGravity

/-! ## 1. Spacelike Separation and No-Signaling -/

/-- Two events `x, y < C.size` are spacelike-separated when they are distinct and neither
causally precedes the other. -/
def Spacelike (C : CausalPoset) (x y : Nat) : Prop :=
  x < C.size ∧ y < C.size ∧ x ≠ y ∧ C.rel x y = false ∧ C.rel y x = false

/-- Inclusive causal future `J⁺(x)` of `x` in `C`: `{y < C.size | y = x ∨ x ≺ y}`. -/
def causalFuture (C : CausalPoset) (x y : Nat) : Prop :=
  (y < C.size ∧ y = x) ∨ C.prec x y

/-- **Spacelike Events Have No Causal Path (`spacelike_no_causal_path`):**
No `CausalChain` exists in either direction between spacelike-separated events `x` and `y`. -/
theorem spacelike_no_causal_path {C : CausalPoset} {x y : Nat} (hSp : Spacelike C x y) :
    (CausalChain C x y → False) ∧ (CausalChain C y x → False) :=
  ⟨fun c => Bool.noConfusion (c.prec.symm.trans hSp.2.2.2.1),
   fun c => Bool.noConfusion (c.prec.symm.trans hSp.2.2.2.2)⟩

/-- For spacelike `x` and `y`, the causal future `J⁺(y)` and causal past `J⁻(x)` are disjoint. -/
theorem spacelike_future_past_disjoint {C : CausalPoset} {x y : Nat}
    (hSp : Spacelike C x y) :
    ∀ w, causalFuture C y w → ¬ causalPast C x w := by
  intro w hFut hPast
  match hFut, hPast with
  | .inl ⟨_, hwy⟩, .inl ⟨_, hwx⟩ =>
    exact hSp.2.2.1 (hwx.symm.trans hwy)
  | .inl ⟨_, hwy⟩, .inr hPrec =>
    have hyx : C.rel y x = true := hwy ▸ hPrec
    exact Bool.noConfusion (hyx.symm.trans hSp.2.2.2.2)
  | .inr hyw, .inl ⟨_, hwx⟩ =>
    have hyx : C.rel y x = true := hwx ▸ hyw
    exact Bool.noConfusion (hyx.symm.trans hSp.2.2.2.2)
  | .inr hyw, .inr hwx =>
    have hy : y < C.size := hSp.2.1
    have hw : w < C.size := (C.bounded y w hyw).2
    have hx : x < C.size := hSp.1
    have hyx : C.rel y x = true := C.trans y w x hy hw hx hyw hwx
    exact Bool.noConfusion (hyx.symm.trans hSp.2.2.2.2)

/-- A local update rule at site `x` depends solely on values inside `causalPast C x`. -/
def LocalCausalRule (C : CausalPoset) (α : Type) (x : Nat) (upd : (Nat → α) → α) : Prop :=
  ∀ s₁ s₂, (∀ z, causalPast C x z → s₁ z = s₂ z) → upd s₁ = upd s₂

/-- Pointwise site update replacing only coordinate `x` by `upd s`. -/
def applyLocalUpdate {α : Type} (x : Nat) (upd : (Nat → α) → α) (s : Nat → α) (z : Nat) : α :=
  match Nat.beq z x with
  | true => upd s
  | false => s z

/-- **Spacelike Cannot Influence (`spacelike_cannot_influence`, `0` axioms):**
For spacelike `x` and `y` in `C`:
1. Any intervention `s'` differing from `s` solely inside `J⁺(y)` leaves every site in `J⁻(x)`
   invariant and leaves any local causal rule `updX` at `x` unchanged.
2. Local causal updates at `x` and `y` commute pointwise (`∀ z`). -/
theorem spacelike_cannot_influence {C : CausalPoset} {α : Type} {x y : Nat}
    (hSp : Spacelike C x y)
    (updX updY : (Nat → α) → α)
    (hRuleX : LocalCausalRule C α x updX)
    (hRuleY : LocalCausalRule C α y updY)
    (s s' : Nat → α)
    (hSupport : ∀ w, ¬ causalFuture C y w → s' w = s w) :
    (∀ w, causalPast C x w → s' w = s w) ∧
    updX s' = updX s ∧
    (∀ z, applyLocalUpdate x updX (applyLocalUpdate y updY s) z =
          applyLocalUpdate y updY (applyLocalUpdate x updX s) z) := by
  have hPastSame : ∀ w, causalPast C x w → s' w = s w := fun w hPast =>
    hSupport w (fun hFut => spacelike_future_past_disjoint hSp w hFut hPast)
  have hUpdXEq : updX s' = updX s := hRuleX s' s hPastSame
  have hXPast : ∀ w, causalPast C x w → applyLocalUpdate y updY s w = s w := by
    intro w hPast
    have hNe : w ≠ y := fun hEq =>
      spacelike_future_past_disjoint hSp y (.inl ⟨hSp.2.1, rfl⟩) (hEq ▸ hPast)
    have hBeq : Nat.beq w y = false :=
      match hb : Nat.beq w y with
      | true => absurd (CoreHelpers.natBeq_true_iff.mp hb) hNe
      | false => rfl
    change (match Nat.beq w y with | true => updY s | false => s w) = s w
    rw [hBeq]
  have hYPast : ∀ w, causalPast C y w → applyLocalUpdate x updX s w = s w := by
    intro w hPast
    have hSpSymm : Spacelike C y x := ⟨hSp.2.1, hSp.1, hSp.2.2.1.symm, hSp.2.2.2.2, hSp.2.2.2.1⟩
    have hNe : w ≠ x := fun hEq =>
      spacelike_future_past_disjoint hSpSymm x (.inl ⟨hSp.1, rfl⟩) (hEq ▸ hPast)
    have hBeq : Nat.beq w x = false :=
      match hb : Nat.beq w x with
      | true => absurd (CoreHelpers.natBeq_true_iff.mp hb) hNe
      | false => rfl
    unfold applyLocalUpdate
    rw [hBeq]
  have hRuleXStep : updX (applyLocalUpdate y updY s) = updX s := hRuleX _ _ hXPast
  have hRuleYStep : updY (applyLocalUpdate x updX s) = updY s := hRuleY _ _ hYPast
  refine ⟨hPastSame, hUpdXEq, fun z => ?_⟩
  cases hzx : Nat.beq z x with
  | true =>
    have hzxEq : z = x := CoreHelpers.natBeq_true_iff.mp hzx
    have hzy : Nat.beq z y = false :=
      match hb : Nat.beq z y with
      | true => absurd (hzxEq.symm.trans (CoreHelpers.natBeq_true_iff.mp hb)) hSp.2.2.1
      | false => rfl
    have hStep1 : applyLocalUpdate x updX (applyLocalUpdate y updY s) z = updX s := by
      change (match Nat.beq z x with | true => updX (applyLocalUpdate y updY s) | false => applyLocalUpdate y updY s z) = updX s
      rw [hzx]
      exact hRuleXStep
    have hStep2 : applyLocalUpdate y updY (applyLocalUpdate x updX s) z = updX s := by
      change (match Nat.beq z y with | true => updY (applyLocalUpdate x updX s) | false => applyLocalUpdate x updX s z) = updX s
      rw [hzy]
      unfold applyLocalUpdate
      rw [hzx]
    exact hStep1.trans hStep2.symm
  | false =>
    cases hzy : Nat.beq z y with
    | true =>
      have hStep1 : applyLocalUpdate x updX (applyLocalUpdate y updY s) z = updY s := by
        change (match Nat.beq z x with | true => updX (applyLocalUpdate y updY s) | false => applyLocalUpdate y updY s z) = updY s
        rw [hzx]
        unfold applyLocalUpdate
        rw [hzy]
      have hStep2 : applyLocalUpdate y updY (applyLocalUpdate x updX s) z = updY s := by
        change (match Nat.beq z y with | true => updY (applyLocalUpdate x updX s) | false => applyLocalUpdate x updX s z) = updY s
        rw [hzy]
        exact hRuleYStep
      exact hStep1.trans hStep2.symm
    | false =>
      unfold applyLocalUpdate
      rw [hzx, hzy]

/-! ## 2. Myrheim–Meyer Causal Dimension Separation (1D vs. 2D vs. 3D) -/

/-- Per-source comparable-pair count `{y < C.size | C.rel x y = true}`. -/
def comparablePairsFrom (C : CausalPoset) (x : Nat) : Nat :=
  sumUpTo (C.rel x) (fun _ => 1) C.size

/-- Total comparable pairs `C₂(C)` across `C : CausalPoset`. -/
def comparablePairs (C : CausalPoset) : Nat :=
  sumUpTo (fun _ => true) (comparablePairsFrom C) C.size

/-- Total unordered distinct pairs `n * (n - 1) / 2` in an `n`-element poset. -/
def totalPairs (n : Nat) : Nat :=
  (n * (n - 1)) / 2

/-- `CausalIso` preserves `comparablePairsFrom x`. -/
theorem causalIso_preserves_comparablePairsFrom {C₁ C₂ : CausalPoset} (iso : CausalIso C₁ C₂)
    {x : Nat} (hx : x < C₁.size) :
    comparablePairsFrom C₁ x = comparablePairsFrom C₂ (iso.fwd x) :=
  sumUpTo_bij C₁.size C₂.size (C₁.rel x) (C₂.rel (iso.fwd x))
    (fun _ => 1) (fun _ => 1) iso.fwd iso.bwd
    (fun y hy hRel => ⟨iso.fwd_lt y hy, (iso.preserves_rel x y hx hy).trans hRel, iso.bwd_fwd y hy, rfl⟩)
    (fun y' hy' hRel' =>
      have hx' : iso.fwd x < C₂.size := iso.fwd_lt x hx
      have hy1 : iso.bwd y' < C₁.size := iso.bwd_lt y' hy'
      have hBack : C₁.rel x (iso.bwd y') = true := by
        have hRef := iso.reflects_rel hx' hy'
        rw [iso.bwd_fwd x hx] at hRef
        exact hRef.trans hRel'
      ⟨hy1, hBack, iso.fwd_bwd y' hy'⟩)

/-- `CausalIso` preserves total comparable pairs `comparablePairs C` (`C₂`). -/
theorem causalIso_preserves_comparablePairs {C₁ C₂ : CausalPoset} (iso : CausalIso C₁ C₂) :
    comparablePairs C₁ = comparablePairs C₂ :=
  sumUpTo_bij C₁.size C₂.size (fun _ => true) (fun _ => true)
    (comparablePairsFrom C₁) (comparablePairsFrom C₂) iso.fwd iso.bwd
    (fun x hx _ => ⟨iso.fwd_lt x hx, rfl, iso.bwd_fwd x hx,
      causalIso_preserves_comparablePairsFrom iso hx⟩)
    (fun y hy _ => ⟨iso.bwd_lt y hy, rfl, iso.fwd_bwd y hy⟩)

/-- 1D total causal chain of size `8` (`x ≺ y ↔ x < y < 8`). -/
def chain1DRel (x y : Nat) : Bool :=
  Nat.blt x y && Nat.blt y 8

/-- Constructive 1D chain poset (`size = 8`, `C₂ = 28`). -/
def chain1DPoset : CausalPoset where
  size := 8
  rel := chain1DRel
  bounded := by
    intro x y h
    cases hxy : Nat.blt x y with
    | false =>
      change (Nat.blt x y && Nat.blt y 8) = true at h
      rw [hxy] at h
      exact Bool.noConfusion h
    | true =>
      cases hy8 : Nat.blt y 8 with
      | false =>
        change (Nat.blt x y && Nat.blt y 8) = true at h
        rw [hxy, hy8] at h
        exact Bool.noConfusion h
      | true =>
        have h1 : x < y := CoreHelpers.natBlt_true_iff.mp hxy
        have h2 : y < 8 := CoreHelpers.natBlt_true_iff.mp hy8
        exact ⟨Nat.lt_trans h1 h2, h2⟩
  irrefl := by
    intro x _
    have hxx : Nat.blt x x = false := CoreHelpers.natBlt_false_iff.mpr (Nat.le_refl x)
    change (Nat.blt x x && Nat.blt x 8) = false
    rw [hxx]
    rfl
  trans := by
    intro x y z hx hy hz hxy hyz
    have h1 : x < y := by
      cases hb : Nat.blt x y with
      | true => exact CoreHelpers.natBlt_true_iff.mp hb
      | false =>
        change (Nat.blt x y && Nat.blt y 8) = true at hxy
        rw [hb] at hxy
        exact Bool.noConfusion hxy
    have h2 : y < z := by
      cases hb : Nat.blt y z with
      | true => exact CoreHelpers.natBlt_true_iff.mp hb
      | false =>
        change (Nat.blt y z && Nat.blt z 8) = true at hyz
        rw [hb] at hyz
        exact Bool.noConfusion hyz
    have hxz : Nat.blt x z = true := CoreHelpers.natBlt_true_iff.mpr (Nat.lt_trans h1 h2)
    have hz8 : Nat.blt z 8 = true := CoreHelpers.natBlt_true_iff.mpr hz
    change (Nat.blt x z && Nat.blt z 8) = true
    rw [hxz, hz8]
    rfl

/-- 2D causal grid `{0, 1} × {0, 1, 2, 3}` of size `8` (`x = 4 * u + v`). -/
def grid2DRel (x y : Nat) : Bool :=
  Nat.blt x 8 && Nat.blt y 8 && Nat.blt x y &&
  Nat.ble (x / 4) (y / 4) && Nat.ble (x % 4) (y % 4)

/-- Helper unpacking `a && b = true`. -/
theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

/-- Constructive 2D causal grid poset (`size = 8`, `C₂ = 22`). -/
def grid2DPoset : CausalPoset where
  size := 8
  rel := grid2DRel
  bounded := by
    intro x y h
    have h1 := bool_and_left (bool_and_left (bool_and_left (bool_and_left h)))
    have h2 := bool_and_right (bool_and_left (bool_and_left (bool_and_left h)))
    exact ⟨CoreHelpers.natBlt_true_iff.mp h1, CoreHelpers.natBlt_true_iff.mp h2⟩
  irrefl := by
    intro x _
    have hxx : Nat.blt x x = false := CoreHelpers.natBlt_false_iff.mpr (Nat.le_refl x)
    change (Nat.blt x 8 && Nat.blt x 8 && Nat.blt x x &&
      Nat.ble (x / 4) (x / 4) && Nat.ble (x % 4) (x % 4)) = false
    rw [hxx]
    cases Nat.blt x 8 <;> rfl
  trans := by
    intro x y z hx hy hz hxy hyz
    have hxyLt : x < y := CoreHelpers.natBlt_true_iff.mp (bool_and_right (bool_and_left (bool_and_left hxy)))
    have hyzLt : y < z := CoreHelpers.natBlt_true_iff.mp (bool_and_right (bool_and_left (bool_and_left hyz)))
    have hx4 : x / 4 ≤ y / 4 := (CoreHelpers.natBle_true_iff (x / 4) (y / 4)).mp
      (bool_and_right (bool_and_left hxy))
    have hy4 : y / 4 ≤ z / 4 := (CoreHelpers.natBle_true_iff (y / 4) (z / 4)).mp
      (bool_and_right (bool_and_left hyz))
    have hxm4 : x % 4 ≤ y % 4 := (CoreHelpers.natBle_true_iff (x % 4) (y % 4)).mp
      (bool_and_right hxy)
    have hym4 : y % 4 ≤ z % 4 := (CoreHelpers.natBle_true_iff (y % 4) (z % 4)).mp
      (bool_and_right hyz)
    change (Nat.blt x 8 && Nat.blt z 8 && Nat.blt x z &&
      Nat.ble (x / 4) (z / 4) && Nat.ble (x % 4) (z % 4)) = true
    rw [CoreHelpers.natBlt_true_iff.mpr hx, CoreHelpers.natBlt_true_iff.mpr hz,
        CoreHelpers.natBlt_true_iff.mpr (Nat.lt_trans hxyLt hyzLt),
        (CoreHelpers.natBle_true_iff (x / 4) (z / 4)).mpr (Nat.le_trans hx4 hy4),
        (CoreHelpers.natBle_true_iff (x % 4) (z % 4)).mpr (Nat.le_trans hxm4 hym4)]
    rfl

/-- 3D Boolean causal cube `{0, 1}³` of size `8`. -/
def cube3DRel (x y : Nat) : Bool :=
  Nat.blt x 8 && Nat.blt y 8 && Nat.blt x y &&
  Nat.ble (x % 2) (y % 2) &&
  Nat.ble ((x / 2) % 2) ((y / 2) % 2) &&
  Nat.ble ((x / 4) % 2) ((y / 4) % 2)

/-- Constructive 3D causal cube poset (`size = 8`, `C₂ = 19`). -/
def cube3DPoset : CausalPoset where
  size := 8
  rel := cube3DRel
  bounded := by
    intro x y h
    have h1 := bool_and_left (bool_and_left (bool_and_left (bool_and_left (bool_and_left h))))
    have h2 := bool_and_right (bool_and_left (bool_and_left (bool_and_left (bool_and_left h))))
    exact ⟨CoreHelpers.natBlt_true_iff.mp h1, CoreHelpers.natBlt_true_iff.mp h2⟩
  irrefl := by
    intro x _
    have hxx : Nat.blt x x = false := CoreHelpers.natBlt_false_iff.mpr (Nat.le_refl x)
    change (Nat.blt x 8 && Nat.blt x 8 && Nat.blt x x &&
      Nat.ble (x % 2) (x % 2) &&
      Nat.ble ((x / 2) % 2) ((x / 2) % 2) &&
      Nat.ble ((x / 4) % 2) ((x / 4) % 2)) = false
    rw [hxx]
    cases Nat.blt x 8 <;> rfl
  trans := by
    intro x y z hx hy hz hxy hyz
    have hxyLt : x < y := CoreHelpers.natBlt_true_iff.mp
      (bool_and_right (bool_and_left (bool_and_left (bool_and_left hxy))))
    have hyzLt : y < z := CoreHelpers.natBlt_true_iff.mp
      (bool_and_right (bool_and_left (bool_and_left (bool_and_left hyz))))
    have hb0xy : x % 2 ≤ y % 2 := (CoreHelpers.natBle_true_iff (x % 2) (y % 2)).mp
      (bool_and_right (bool_and_left (bool_and_left hxy)))
    have hb0yz : y % 2 ≤ z % 2 := (CoreHelpers.natBle_true_iff (y % 2) (z % 2)).mp
      (bool_and_right (bool_and_left (bool_and_left hyz)))
    have hb1xy : (x / 2) % 2 ≤ (y / 2) % 2 :=
      (CoreHelpers.natBle_true_iff ((x / 2) % 2) ((y / 2) % 2)).mp
        (bool_and_right (bool_and_left hxy))
    have hb1yz : (y / 2) % 2 ≤ (z / 2) % 2 :=
      (CoreHelpers.natBle_true_iff ((y / 2) % 2) ((z / 2) % 2)).mp
        (bool_and_right (bool_and_left hyz))
    have hb2xy : (x / 4) % 2 ≤ (y / 4) % 2 :=
      (CoreHelpers.natBle_true_iff ((x / 4) % 2) ((y / 4) % 2)).mp (bool_and_right hxy)
    have hb2yz : (y / 4) % 2 ≤ (z / 4) % 2 :=
      (CoreHelpers.natBle_true_iff ((y / 4) % 2) ((z / 4) % 2)).mp (bool_and_right hyz)
    change (Nat.blt x 8 && Nat.blt z 8 && Nat.blt x z &&
      Nat.ble (x % 2) (z % 2) &&
      Nat.ble ((x / 2) % 2) ((z / 2) % 2) &&
      Nat.ble ((x / 4) % 2) ((z / 4) % 2)) = true
    rw [CoreHelpers.natBlt_true_iff.mpr hx, CoreHelpers.natBlt_true_iff.mpr hz,
        CoreHelpers.natBlt_true_iff.mpr (Nat.lt_trans hxyLt hyzLt),
        (CoreHelpers.natBle_true_iff (x % 2) (z % 2)).mpr (Nat.le_trans hb0xy hb0yz),
        (CoreHelpers.natBle_true_iff ((x / 2) % 2) ((z / 2) % 2)).mpr (Nat.le_trans hb1xy hb1yz),
        (CoreHelpers.natBle_true_iff ((x / 4) % 2) ((z / 4) % 2)).mpr (Nat.le_trans hb2xy hb2yz)]
    rfl

/-- Exact comparable-pair counts (`C₂`) on equal-size (`size = 8`, `totalPairs = 28`) 1D/2D/3D witnesses. -/
theorem dimension_comparable_pair_counts :
    comparablePairs chain1DPoset = 28 ∧
    comparablePairs grid2DPoset = 22 ∧
    comparablePairs cube3DPoset = 19 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **Myrheim–Meyer Causal Dimension Split (`dimension_split_1d_2d_3d`, `0` axioms):**
On equal-cardinality (`size = 8`, `totalPairs = 28`) constructive 1D chain, 2D causal grid, and
3D causal cube witnesses:
1. Exact `Nat` cross-multiplication strictly separates their Myrheim–Meyer ordering fractions:
   `C₂(3D) / P(3D) < C₂(2D) / P(2D) < C₂(1D) / P(1D)` (`19 * 28 < 22 * 28 < 28 * 28`).
2. Because `CausalIso` preserves `comparablePairs`, no two of these equal-size posets are
   causally isomorphic (`CausalIso ... → False`). -/
theorem dimension_split_1d_2d_3d :
    (comparablePairs cube3DPoset * totalPairs grid2DPoset.size <
     comparablePairs grid2DPoset * totalPairs cube3DPoset.size ∧
     comparablePairs grid2DPoset * totalPairs chain1DPoset.size <
     comparablePairs chain1DPoset * totalPairs grid2DPoset.size) ∧
    ((CausalIso chain1DPoset grid2DPoset → False) ∧
     (CausalIso grid2DPoset cube3DPoset → False) ∧
     (CausalIso chain1DPoset cube3DPoset → False)) := by
  have hCounts := dimension_comparable_pair_counts
  have h32 : comparablePairs cube3DPoset * totalPairs grid2DPoset.size <
      comparablePairs grid2DPoset * totalPairs cube3DPoset.size := by
    rw [hCounts.2.2, hCounts.2.1]
    decide
  have h21 : comparablePairs grid2DPoset * totalPairs chain1DPoset.size <
      comparablePairs chain1DPoset * totalPairs grid2DPoset.size := by
    rw [hCounts.2.1, hCounts.1]
    decide
  refine ⟨⟨h32, h21⟩, ⟨fun iso => ?_, fun iso => ?_, fun iso => ?_⟩⟩
  · have hEq := causalIso_preserves_comparablePairs iso
    rw [hCounts.1, hCounts.2.1] at hEq
    exact absurd hEq (by decide)
  · have hEq := causalIso_preserves_comparablePairs iso
    rw [hCounts.2.1, hCounts.2.2] at hEq
    exact absurd hEq (by decide)
  · have hEq := causalIso_preserves_comparablePairs iso
    rw [hCounts.1, hCounts.2.2] at hEq
    exact absurd hEq (by decide)

/-! ## 3. Bridge to `Becoming.Viability.Kernel` (`Gfp`) and `OpenFuture` (`SeqGrowthStep`) -/

/-- Under a Rideout–Sorkin `SeqGrowthStep C C'`, every causal relation from any element `w` to an
existing element `y < C.size` forces `w < C.size`. -/
theorem seqGrowthStep_pred_lt {C C' : CausalPoset} (hStep : SeqGrowthStep C C')
    {w y : Nat} (hy : y < C.size) (hwy : C'.rel w y = true) : w < C.size := by
  have hwLt' : w < C.size + 1 := hStep.size_eq ▸ (C'.bounded w y hwy).1
  match Nat.lt_or_ge w C.size with
  | .inl h => exact h
  | .inr hGe =>
    have hwEq : w = C.size := Nat.le_antisymm (Nat.le_of_lt_succ hwLt') hGe
    have hBad : C'.rel C.size y = true := hwEq ▸ hwy
    exact Bool.noConfusion (hBad.symm.trans (hStep.no_future_to_old y hy))

/-- Forward transport of a `CausalChain C x y` across a `SeqGrowthStep C C'`. -/
def seqGrowth_liftChain {C C' : CausalPoset} (hStep : SeqGrowthStep C C') :
    {x y : Nat} → CausalChain C x y → CausalChain C' x y
  | x, y, .step hxy =>
    .step ((hStep.old_equiv x y (C.bounded x y hxy).1 (C.bounded x y hxy).2).trans hxy)
  | x, _, .cons hxw rest =>
    .cons ((hStep.old_equiv x _ (C.bounded x _ hxw).1 (C.bounded x _ hxw).2).trans hxw)
      (seqGrowth_liftChain hStep rest)

theorem seqGrowth_liftChain_len {C C' : CausalPoset} (hStep : SeqGrowthStep C C') :
    ∀ {x y : Nat} (c : CausalChain C x y), (seqGrowth_liftChain hStep c).len = c.len
  | _, _, .step _ => rfl
  | _, _, .cons _ rest => congrArg (1 + ·) (seqGrowth_liftChain_len hStep rest)

/-- Backward restriction of a `CausalChain C' x y` to `C` whenever `y < C.size`. -/
def seqGrowth_restrictChain {C C' : CausalPoset} (hStep : SeqGrowthStep C C') :
    ∀ {x y : Nat}, y < C.size → CausalChain C' x y → CausalChain C x y
  | x, y, hy, .step hxy =>
    have hx : x < C.size := seqGrowthStep_pred_lt hStep hy hxy
    .step ((hStep.old_equiv x y hx hy).symm.trans hxy)
  | x, y, hy, .cons (w := w) hxw rest =>
    have hwy : C'.rel w y = true := rest.prec
    have hw : w < C.size := seqGrowthStep_pred_lt hStep hy hwy
    have hx : x < C.size := seqGrowthStep_pred_lt hStep hw hxw
    .cons ((hStep.old_equiv x w hx hw).symm.trans hxw)
      (seqGrowth_restrictChain hStep hy rest)

theorem seqGrowth_restrictChain_len {C C' : CausalPoset} (hStep : SeqGrowthStep C C') :
    ∀ {x y : Nat} (hy : y < C.size) (c : CausalChain C' x y),
      (seqGrowth_restrictChain hStep hy c).len = c.len
  | _, _, _, .step _ => rfl
  | _, _, hy, .cons _ rest => congrArg (1 + ·) (seqGrowth_restrictChain_len hStep hy rest)

/-- A single Rideout–Sorkin `SeqGrowthStep C C'` preserves `properTime C x y` for all existing
events `x, y < C.size`. -/
theorem seqGrowthStep_preserves_properTime {C C' : CausalPoset} (hStep : SeqGrowthStep C C')
    {x y : Nat} (hx : x < C.size) (hy : y < C.size) :
    properTime C' x y = properTime C x y := by
  cases hRel : C.rel x y with
  | false =>
    have hRel' : C'.rel x y = false := (hStep.old_equiv x y hx hy).trans hRel
    rw [properTime_eq_zero_of_not_prec C' hRel', properTime_eq_zero_of_not_prec C hRel]
  | true =>
    have hRel' : C'.rel x y = true := (hStep.old_equiv x y hx hy).trans hRel
    match exists_max_causalChain C hRel, exists_max_causalChain C' hRel' with
    | ⟨c, hc⟩, ⟨c', hc'⟩ =>
      have hLe1 : properTime C x y ≤ properTime C' x y := by
        rw [← hc, ← seqGrowth_liftChain_len hStep c]
        exact causalChain_len_le_properTime (seqGrowth_liftChain hStep c)
      have hLe2 : properTime C' x y ≤ properTime C x y := by
        rw [← hc', ← seqGrowth_restrictChain_len hStep hy c']
        exact causalChain_len_le_properTime (seqGrowth_restrictChain hStep hy c')
      exact Nat.le_antisymm hLe2 hLe1

/-- Existing-pair geodesic proper-time invariant under `seqGrowthProcess`. -/
def GeodesicTimeAnchor (x y len : Nat) (C : CausalPoset) : Prop :=
  x < C.size ∧ y < C.size ∧ properTime C x y = len

/-- **Geodesic Persistence in `Becoming.Viability.Kernel` (`Gfp`) (`geodesic_persists_in_viability_kernel`):**
Whenever `GeodesicTimeAnchor x y len C` holds, it is `Modal.Closed` under `procStepRel seqGrowthProcess`,
and `C` lies inside both `Becoming.Viability.Kernel seqGrowthProcess (GeodesicTimeAnchor x y len)`
and `Becoming.Kernel.Modal.Gfp (guardBoxOp (procStepRel seqGrowthProcess) (GeodesicTimeAnchor x y len))`. -/
theorem geodesic_persists_in_viability_kernel (x y len : Nat) :
    Closed (procStepRel seqGrowthProcess) (GeodesicTimeAnchor x y len) ∧
    (∀ C, GeodesicTimeAnchor x y len C →
      Viability.Kernel seqGrowthProcess (GeodesicTimeAnchor x y len) C ∧
      Gfp (guardBoxOp (procStepRel seqGrowthProcess) (GeodesicTimeAnchor x y len)) C) := by
  have hInv : Invariant seqGrowthProcess (GeodesicTimeAnchor x y len) := by
    intro C _ C' hStep ⟨hx, hy, hEq⟩
    have hx' : x < C'.size := hStep.size_eq.symm ▸ Nat.lt_succ_of_lt hx
    have hy' : y < C'.size := hStep.size_eq.symm ▸ Nat.lt_succ_of_lt hy
    exact ⟨hx', hy', (seqGrowthStep_preserves_properTime hStep hx hy).trans hEq⟩
  have hClosed : Closed (procStepRel seqGrowthProcess) (GeodesicTimeAnchor x y len) :=
    closed_iff_process_invariant.mpr hInv
  have hCert : Viability.Certificate seqGrowthProcess
      (GeodesicTimeAnchor x y len) (GeodesicTimeAnchor x y len) :=
    ⟨fun _ h => h, hInv⟩
  refine ⟨hClosed, fun C hAnchor => ?_⟩
  have hK : Viability.Kernel seqGrowthProcess (GeodesicTimeAnchor x y len) C := hCert.kernel hAnchor
  exact ⟨hK, (Viability.kernel_iff_gfp).mp hK⟩

/-- `AG EF` open-future reachability over `seqGrowthProcess` (defined via `Becoming.Reach` and
equivalent to `Viability.Kernel` / `Modal.Gfp` of reachability guards). -/
def CausalOpenFuture (targets : (CausalPoset → Prop) → Prop) (C : CausalPoset) : Prop :=
  ∀ D, Reach seqGrowthProcess C D → ∀ g, targets g → ∃ E, Reach seqGrowthProcess D E ∧ g E

/-- Target family of unbounded causal-poset cardinalities `k ≤ E.size`. -/
def UnboundedGrowthTarget (g : CausalPoset → Prop) : Prop :=
  ∃ k : Nat, ∀ E : CausalPoset, k ≤ E.size → g E

/-- Constructive `n`-step isolated growth path increasing `C.size` by `n`. -/
theorem isolated_growth_reach (C : CausalPoset) :
    ∀ n : Nat, ∃ E : CausalPoset, Reach seqGrowthProcess C E ∧ E.size = C.size + n
  | 0 => ⟨C, Reach.refl seqGrowthProcess C, rfl⟩
  | n + 1 =>
    match isolated_growth_reach C n with
    | ⟨E, hReach, hSz⟩ =>
      have hStep : SeqGrowthStep E (isolatedBirthPoset E) :=
        birthPoset_step E (fun _ => false) (fun _ _ _ _ _ h => Bool.noConfusion h)
      ⟨isolatedBirthPoset E, Reach.trans hReach (Reach.of_step (a := ()) hStep),
       by change E.size + 1 = C.size + (n + 1); rw [hSz, Nat.add_assoc]⟩

/-- **Unbounded Open Future under `SeqGrowthStep` (`seqGrowth_open_future_unbounded`, `0` axioms):**
Every `C : CausalPoset` satisfies `CausalOpenFuture UnboundedGrowthTarget C` and lies in the
corresponding `Becoming.Viability.Kernel` / `Modal.Gfp` of `seqGrowthProcess`. -/
theorem seqGrowth_open_future_unbounded (C : CausalPoset) :
    CausalOpenFuture UnboundedGrowthTarget C ∧
    Gfp (guardBoxOp (procStepRel seqGrowthProcess)
      (fun D => ∀ g, UnboundedGrowthTarget g → ∃ E, Reach seqGrowthProcess D E ∧ g E)) C := by
  have hOpen : CausalOpenFuture UnboundedGrowthTarget C := by
    intro D _ g ⟨k, hk⟩
    match isolated_growth_reach D k with
    | ⟨E, hDE, hSz⟩ =>
      exact ⟨E, hDE, hk E (hSz ▸ Nat.le_add_left k D.size)⟩
  have hKern : Viability.Kernel seqGrowthProcess
      (fun D => ∀ g, UnboundedGrowthTarget g → ∃ E, Reach seqGrowthProcess D E ∧ g E) C :=
    fun D hCD => hOpen D hCD
  exact ⟨hOpen, (Viability.kernel_iff_gfp).mp hKern⟩

end CausalMetricEquivalence
