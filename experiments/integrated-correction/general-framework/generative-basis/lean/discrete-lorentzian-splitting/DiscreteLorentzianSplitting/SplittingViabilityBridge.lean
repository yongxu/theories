import Becoming.Kernel.Modal
import Becoming.Viability
import CFP9DiscreteGaugeGravity.DynamicCausalSets
import CausalMetricEquivalence.CausalOrderToConformalMetric
import CausalMetricEquivalence.CausalDimensionAndNoSignaling
import DiscreteLorentzianSplitting.DiscreteBusemannAndCoRays
import DiscreteLorentzianSplitting.RadarSpatialMetric

/-!
# Viability `Gfp` Persistence and `CausalMetricEquivalence` Bridge (`DiscreteLorentzianSplitting.SplittingViabilityBridge`)

Pure `0`-axiom `[]`, `Init`-only `L1` module extending `Becoming.Kernel.Modal`,
`Becoming.Viability`, `CFP9DiscreteGaugeGravity.DynamicCausalSets`,
`CausalMetricEquivalence`, and `DiscreteLorentzianSplitting` without `Mathlib`, `Std`, `Lean`,
`propext`, `Classical.choice`, `Quot.sound`, `sorry`, `admit`, or `axiom`.

Formalizes:
1. **Parallel-line `Viability.Kernel` & `Modal.Gfp` persistence (`parallelShiftProcess`, `parallel_lines_persist_in_viability_kernel`):**
   Every step along a parallel worldline `w : Slice → Int → X` preserves completeness of the
   timelike line and zero-gap fiber calibration, placing every parallel-line state inside both
   `Becoming.Viability.Kernel` and `Becoming.Kernel.Modal.Gfp`.
2. **Sequential-growth persistence of parallel causal geodesics (`parallel_lines_seqGrowth_gfp`):**
   Using `CausalMetricEquivalence.seqGrowthStep_preserves_properTime`, proves that paired equal-time
   geodesic anchors persist eternally under Rideout–Sorkin `seqGrowthProcess` inside
   `Becoming.Viability.Kernel` and `Becoming.Kernel.Modal.Gfp`.
3. **Bridge to `CausalMetricEquivalence.properTime_reverse_triangle` (`causalPosetToSignedCausalSpace`, `causalPoset_busemann_steep_from_properTime`):**
   Embeds every finite `CausalPoset` (`CFP9DiscreteGaugeGravity.DynamicCausalSets`) into a
   `SignedCausalSpace Nat` using `CausalMetricEquivalence.properTime` and derives its reverse
   triangle inequality directly from `CausalMetricEquivalence.properTime_reverse_triangle`, lifting
   Busemann steepness and sandwich ordering onto arbitrary discrete causal posets.
-/

namespace DiscreteLorentzianSplitting

open Becoming
open Generative
open Becoming.Kernel.Modal
open CFP9DiscreteGaugeGravity
open CausalMetricEquivalence

/-! ## 1. `Viability.Kernel` / `Gfp` Persistence Along Parallel Lines -/

/-- Discrete time-translation process along parallel worldlines `w : Slice → Int → X`. -/
def parallelShiftProcess {X Slice : Type} (_w : Slice → Int → X) :
    Process (Slice × Int) Int :=
  ⟨fun s dt s' => s'.1 = s.1 ∧ s'.2 = s.2 + dt⟩

/-- State `(p, t)` lies on a complete integer timelike line `w p` in `S`. -/
def OnCompleteParallelLine {X Slice : Type} (S : SignedCausalSpace X)
    (w : Slice → Int → X) (s : Slice × Int) : Prop :=
  IsCompleteTimelikeLine S (w s.1)

/-- State `(p, t)` lies on a complete parallel line `w p` calibrated at zero Busemann gap to
reference line `w p₀` at every integer time on fiber `p`. -/
def ParallelZeroGapFiber {X Slice : Type} (S : SignedCausalSpace X)
    (w : Slice → Int → X) (p₀ : Slice) (s : Slice × Int) : Prop :=
  IsCompleteTimelikeLine S (w s.1) ∧
  ∀ u : Int, ∃ r : Nat, busemannGap S (w p₀) (w s.1 u) r r = 0

/-- **Parallel Lines Persist in `Becoming.Viability.Kernel` & `Modal.Gfp` (`parallel_lines_persist_in_viability_kernel`, `0` axioms):**
Both `OnCompleteParallelLine` and `ParallelZeroGapFiber` are `Modal.Closed` under
`procStepRel (parallelShiftProcess w)` and sit inside `Becoming.Viability.Kernel` and
`Becoming.Kernel.Modal.Gfp`. -/
theorem parallel_lines_persist_in_viability_kernel {X Slice : Type}
    (S : SignedCausalSpace X) (w : Slice → Int → X) :
    Closed (procStepRel (parallelShiftProcess w)) (OnCompleteParallelLine S w) ∧
    (∀ s : Slice × Int, OnCompleteParallelLine S w s →
      Viability.Kernel (parallelShiftProcess w) (OnCompleteParallelLine S w) s ∧
      Gfp (guardBoxOp (procStepRel (parallelShiftProcess w)) (OnCompleteParallelLine S w)) s) := by
  have hInv : Invariant (parallelShiftProcess w) (OnCompleteParallelLine S w) := by
    intro s _ s' hStep hs
    change s'.1 = s.1 ∧ s'.2 = s.2 + _ at hStep
    change IsCompleteTimelikeLine S (w s'.1)
    rw [hStep.1]
    exact hs
  have hClosed : Closed (procStepRel (parallelShiftProcess w)) (OnCompleteParallelLine S w) :=
    closed_iff_process_invariant.mpr hInv
  have hCert : Viability.Certificate (parallelShiftProcess w)
      (OnCompleteParallelLine S w) (OnCompleteParallelLine S w) :=
    ⟨fun _ h => h, hInv⟩
  refine ⟨hClosed, fun s hs => ?_⟩
  have hKern := hCert.kernel hs
  exact ⟨hKern, (Viability.kernel_iff_gfp).mp hKern⟩

/-- Zero-gap parallel fibers persist eternally in `Becoming.Viability.Kernel` and `Modal.Gfp`. -/
theorem parallel_zero_gap_fiber_gfp {X Slice : Type}
    (S : SignedCausalSpace X) (w : Slice → Int → X) (p₀ : Slice) :
    Closed (procStepRel (parallelShiftProcess w)) (ParallelZeroGapFiber S w p₀) ∧
    (∀ s : Slice × Int, ParallelZeroGapFiber S w p₀ s →
      Viability.Kernel (parallelShiftProcess w) (ParallelZeroGapFiber S w p₀) s ∧
      Gfp (guardBoxOp (procStepRel (parallelShiftProcess w))
        (ParallelZeroGapFiber S w p₀)) s) := by
  have hInv : Invariant (parallelShiftProcess w) (ParallelZeroGapFiber S w p₀) := by
    intro s _ s' hStep hs
    change s'.1 = s.1 ∧ s'.2 = s.2 + _ at hStep
    change IsCompleteTimelikeLine S (w s'.1) ∧
      ∀ u : Int, ∃ r : Nat, busemannGap S (w p₀) (w s'.1 u) r r = 0
    rw [hStep.1]
    exact hs
  have hClosed : Closed (procStepRel (parallelShiftProcess w)) (ParallelZeroGapFiber S w p₀) :=
    closed_iff_process_invariant.mpr hInv
  have hCert : Viability.Certificate (parallelShiftProcess w)
      (ParallelZeroGapFiber S w p₀) (ParallelZeroGapFiber S w p₀) :=
    ⟨fun _ h => h, hInv⟩
  refine ⟨hClosed, fun s hs => ?_⟩
  have hKern := hCert.kernel hs
  exact ⟨hKern, (Viability.kernel_iff_gfp).mp hKern⟩

/-! ## 2. Sequential-Growth Persistence of Parallel Causal Geodesic Segments -/

/-- Paired geodesic proper-time anchor for parallel causal segments `(x, y)` and `(u, v)` of
equal proper time `len` in a `CausalPoset`. -/
def ParallelGeodesicAnchor (x y u v len : Nat) (C : CausalPoset) : Prop :=
  x < C.size ∧ y < C.size ∧ u < C.size ∧ v < C.size ∧
  properTime C x y = len ∧ properTime C u v = len

/-- **Parallel Geodesic Anchors Persist in `Viability.Kernel` / `Gfp` Under Sequential Growth (`parallel_lines_seqGrowth_gfp`, `0` axioms):**
Every Rideout–Sorkin `SeqGrowthStep` preserves `ParallelGeodesicAnchor`, placing every anchored
`CausalPoset` inside `Becoming.Viability.Kernel seqGrowthProcess` and `Modal.Gfp`. -/
theorem parallel_lines_seqGrowth_gfp (x y u v len : Nat) :
    Closed (procStepRel seqGrowthProcess) (ParallelGeodesicAnchor x y u v len) ∧
    (∀ C, ParallelGeodesicAnchor x y u v len C →
      Viability.Kernel seqGrowthProcess (ParallelGeodesicAnchor x y u v len) C ∧
      Gfp (guardBoxOp (procStepRel seqGrowthProcess) (ParallelGeodesicAnchor x y u v len)) C) := by
  have hInv : Invariant seqGrowthProcess (ParallelGeodesicAnchor x y u v len) := by
    intro C _ C' hStep ⟨hx, hy, hu, hv, hxy, huv⟩
    have hx' : x < C'.size := hStep.size_eq.symm ▸ Nat.lt_succ_of_lt hx
    have hy' : y < C'.size := hStep.size_eq.symm ▸ Nat.lt_succ_of_lt hy
    have hu' : u < C'.size := hStep.size_eq.symm ▸ Nat.lt_succ_of_lt hu
    have hv' : v < C'.size := hStep.size_eq.symm ▸ Nat.lt_succ_of_lt hv
    exact ⟨hx', hy', hu', hv',
      (seqGrowthStep_preserves_properTime hStep hx hy).trans hxy,
      (seqGrowthStep_preserves_properTime hStep hu hv).trans huv⟩
  have hClosed : Closed (procStepRel seqGrowthProcess) (ParallelGeodesicAnchor x y u v len) :=
    closed_iff_process_invariant.mpr hInv
  have hCert : Viability.Certificate seqGrowthProcess
      (ParallelGeodesicAnchor x y u v len) (ParallelGeodesicAnchor x y u v len) :=
    ⟨fun _ h => h, hInv⟩
  refine ⟨hClosed, fun C hAnchor => ?_⟩
  have hKern := hCert.kernel hAnchor
  exact ⟨hKern, (Viability.kernel_iff_gfp).mp hKern⟩

/-! ## 3. Bridge to `CausalMetricEquivalence.properTime_reverse_triangle` -/

theorem causalPoset_rel_self_false (C : CausalPoset) (x : Nat) : C.rel x x = false := by
  cases h : C.rel x x with
  | false => rfl
  | true =>
    have hx : x < C.size := (C.bounded x x h).1
    exact absurd (h.symm.trans (C.irrefl x hx)) (by decide)

/-- Every finite `CausalPoset` from `CFP9DiscreteGaugeGravity.DynamicCausalSets` induces a
`SignedCausalSpace Nat` whose `tau` is `Int.ofNat (properTime C x y)` and whose reverse triangle
inequality is `CausalMetricEquivalence.properTime_reverse_triangle`. -/
def causalPosetToSignedCausalSpace (C : CausalPoset) : SignedCausalSpace Nat where
  le x y := x = y ∨ C.prec x y
  tau x y := Int.ofNat (properTime C x y)
  le_refl x := Or.inl rfl
  le_trans := by
    intro x y z hxy hyz
    cases hxy with
    | inl hEq => exact hEq ▸ hyz
    | inr hPrecXY =>
      cases hyz with
      | inl hEq => exact Or.inr (hEq ▸ hPrecXY)
      | inr hPrecYZ =>
        have hx : x < C.size := (C.bounded x y hPrecXY).1
        have hy : y < C.size := (C.bounded x y hPrecXY).2
        have hz : z < C.size := (C.bounded y z hPrecYZ).2
        exact Or.inr (C.trans x y z hx hy hz hPrecXY hPrecYZ)
  tau_nonneg x y _ := Int.natCast_nonneg (properTime C x y)
  tau_self x := by
    rw [properTime_eq_zero_of_not_prec C (causalPoset_rel_self_false C x)]
    rfl
  reverse_triangle := by
    intro x y z hxy hyz
    cases hxy with
    | inl hEq =>
      rw [← hEq, properTime_eq_zero_of_not_prec C (causalPoset_rel_self_false C x)]
      change (0 : Int) + Int.ofNat (properTime C x z) ≤ Int.ofNat (properTime C x z)
      rw [Int.zero_add]
      exact Int.le_refl _
    | inr hPrecXY =>
      cases hyz with
      | inl hEq =>
        rw [← hEq, properTime_eq_zero_of_not_prec C (causalPoset_rel_self_false C y)]
        change Int.ofNat (properTime C x y) + (0 : Int) ≤ Int.ofNat (properTime C x y)
        rw [Int.add_zero]
        exact Int.le_refl _
      | inr hPrecYZ =>
        have hRev := properTime_reverse_triangle C hPrecXY hPrecYZ
        change Int.ofNat (properTime C x y) + Int.ofNat (properTime C y z) ≤
          Int.ofNat (properTime C x z)
        have hAdd : Int.ofNat (properTime C x y) + Int.ofNat (properTime C y z) =
            Int.ofNat (properTime C x y + properTime C y z) := rfl
        rw [hAdd]
        exact Int.ofNat_le.mpr hRev

/-- **Busemann Steepness and Sandwich from `properTime_reverse_triangle` (`causalPoset_busemann_steep_from_properTime`, `0` axioms):**
In `causalPosetToSignedCausalSpace C`, any strict causal step `C.prec x y` advances both
`bPlusApprox` and `bMinusApprox` by at least `Int.ofNat (properTime C x y)`, and every
bracketed element satisfies `bMinusApprox ≤ bPlusApprox`. -/
theorem causalPoset_busemann_steep_from_properTime (C : CausalPoset) (γ : Int → Nat)
    (hLine : IsCompleteTimelikeLine (causalPosetToSignedCausalSpace C) γ)
    {x y : Nat} (hxy : C.prec x y) :
    (∀ r : Nat, (causalPosetToSignedCausalSpace C).le y (γ (Int.ofNat r)) →
      bPlusApprox (causalPosetToSignedCausalSpace C) γ x r + Int.ofNat (properTime C x y) ≤
      bPlusApprox (causalPosetToSignedCausalSpace C) γ y r) ∧
    (∀ r : Nat, (causalPosetToSignedCausalSpace C).le (γ (- Int.ofNat r)) x →
      bMinusApprox (causalPosetToSignedCausalSpace C) γ x r + Int.ofNat (properTime C x y) ≤
      bMinusApprox (causalPosetToSignedCausalSpace C) γ y r) ∧
    (∀ r₁ r₂ : Nat,
      (causalPosetToSignedCausalSpace C).le (γ (- Int.ofNat r₁)) x →
      (causalPosetToSignedCausalSpace C).le x (γ (Int.ofNat r₂)) →
      bMinusApprox (causalPosetToSignedCausalSpace C) γ x r₁ ≤
      bPlusApprox (causalPosetToSignedCausalSpace C) γ x r₂) :=
  have hLe : (causalPosetToSignedCausalSpace C).le x y := Or.inr hxy
  have hSteep := busemann_steep_time_function (S := causalPosetToSignedCausalSpace C) (γ := γ) hLe
  exact ⟨hSteep.1, hSteep.2, fun _ _ hPast hFut =>
    bMinusApprox_le_bPlusApprox hLine hPast hFut⟩

end DiscreteLorentzianSplitting
