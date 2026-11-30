import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import OpenConcern.Core
import Mathlib.Analysis.ODE.DiscreteGronwall
import OpenOntology.ContinuousCondensation
import UniversalKernel.Base
import UniversalKernel.UniversalLaws
import ObservationalFidelity
import Becoming.EvaluativeIndependence
import GenerativeViability.ContinuousFEPBridge
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# Replicator selection between two prestated types, discounting and minority-harm tubes (`OpenConcern.ReplicatorThresholds`)

Deep-Water Track B `#26 OpenConcern`, 28 November 2026. Strictly `L2` Mathlib
layer with zero project-`L3` imports (zero direct or transitive imports of `QuantumOperatorLayer`,
`OpenOntology.OperatorTower`, `ScaleIrreducibility.OperatorBoundary`,
`GenerativeViability.DynamicSubalgebraBoundary`, `UniversalKernel.Instances`,
`UniversalKernel.ClassicalitySeparations`, or `OpenConcern.OperatorConcern`; note that Mathlib's general
`Analysis` import closure transitively includes `Mathlib.Analysis.CStarAlgebra.Basic`), formalizing
two-type replicator selection with prestated returns, bistable hysteresis, horizon discounting, and
approximate-condensation minority-harm tubes:

1. **Replicator Helpers & Assortment and Reciprocal-Gate Threshold (`(r + (1 - r) * q) * b` vs `c`):**
   - `geom_pow_eventually_lt`, `replicatorStep` with interior invariance (`replicatorStep_mem_Ioo`),
     `one_sub_replicatorStep`, `replicatorStep_sub_self`, `replicatorStep_odds`,
     `replicatorStep_invOdds`, `replicatorStep_zero`, `replicatorStep_one`.
   - `AssortmentParams`, `effectiveCoupling P := P.r + (1 - P.r) * P.q`, `wideReturn`,
     `narrowReturn`, `assortAdvantage`, `wideReturn_sub_narrowReturn`, `assortStep`, `assortOrbit`.
   - `assort_phase_drift_sign_iff`: exact `< / = / >` trichotomy around `effectiveCoupling P * P.b` vs `P.c`.
   - `assortOrbit_to_zero_of_coupling_lt`: for the two-type replicator step with prestated returns,
     under `effectiveCoupling P * P.b < P.c` the share obeys the geometric bound
     `ρ ^ n * (x₀ / (1 - x₀))` and decays to `0`.
   - `assortOrbit_kernel_to_one_of_lt_coupling`: under `P.c < effectiveCoupling P * P.b`, the
     share stays in `Becoming.Viability.Kernel` on `[x₀, 1)` and converges geometrically to `1`
     (`1 - x_n ≤ σ ^ n * ((1 - x₀) / x₀)`).
   - Concrete rational threshold-crossing witnesses `subcriticalAssortWitness` (`3/5 < 1`) and
     `supercriticalAssortWitness` (`6/5 > 1`), joined in `assortment_threshold_crossing_witness`.
2. **Bistable Synergy / Critical-Mass Tipping Point & Hysteresis:**
   - `BistableSynergyParams`, `tippingPoint S := (S.c - S.b₀) / S.s`, `synergyWideReturn`,
     `synergyNarrowReturn`, `synergyStep`, `synergyOrbit`.
   - `synergyOrbit_two_basins_at_tippingPoint`: for the two-type replicator step with prestated
     returns, `tippingPoint S ∈ (0, 1)` is a fixed point splitting two basins: from `(0, x*)` the
     share stays in `Viability.Kernel` on `(0, x₀]` and decays geometrically to `0`; from `(x*, 1)`
     it stays in `Viability.Kernel` on `[x₀, 1)` and converges geometrically to `1`.
   - `bistable_hysteresis_basin_kept_after_parameter_return`: temporary outlay shock pushes an initially persistent
     population below `x*_low` so restoring `S_low` still collapses to `0`; conversely, temporary
     seeding/subsidy pushes an initially collapsing population above `x*_high` so restoring `S_high`
     still converges to `1`.
   - Concrete rational witnesses `bistableWitness`, `hysteresisLowWitness`, `hysteresisHighWitness`,
     and `bistable_rational_witness`.
3. **Geometric Horizon Discount Threshold (`γ_crit = c / (b + c)`), One-Way Downstream Impossibility,
   and Pure-`L2` Myopia Non-Entailment:**
   - `geometricStreamValue`, `finiteGeometricStreamValue`, `finiteGeometricSum_eq`, `DiscountParams`,
     `discountCrit`, `discount_myopia_phase_threshold_iff`.
   - `oneway_downstream_no_discount_threshold`: when mediated return `b = 0` and `0 < c`,
     `geometricStreamValue γ 0 = 0 < c` and `finiteGeometricStreamValue γ 0 N = 0 < c` hold for
     every `γ ∈ [0, 1)` (in particular every `γ ∈ (0, 1)`) and every finite horizon `N`.
   - `l2_real_myopia_not_entails`: pure-`L2` self-contained non-entailment via
     `Becoming.EvaluativeIndependence.independent_of_dynamics` (both uniform real tail myopia and
     discount-factor myopia).
4. **`ApproxCondensation` & `FastSlowManifold` Minority-Harm Tube + Exact `1/8` Threshold Sharpness:**
   - `minoritySafe`, `tvDist_bool_eq`, `macroZeroHarmKernel`, `safeHarmMicroKernel` (`δ = 1/10 ≤ 1/8`),
     `leakyHarmMicroKernel` (`δ = 1/5 > 1/8`), `safeHarmApproxCondensation`,
     `leakyHarmApproxCondensation`.
   - `approxCondensation_minority_harm_tube` (joining `approxCondensation_transfers_viability_kernel`,
     `ObservationalFidelity.kernel_contraction_tube_via_metricLaxSim`, and `viability_risk_transfer_bound`).
   - `fastSlow_concern_harm_tube` (joining `fastSlow_induces_macro_contractive_tube` and
     `fastSlow_exact_decay_to_manifold`).
   - `excess_harm_leakage_breaks_minority_protection_witness`: concrete silent step-2 breach witness
     comparing `safeHarmMicroKernel` (`δ = 1/10`, eternal `Viability.Kernel (minoritySafe (1 / 4))`)
     against `leakyHarmMicroKernel` (`δ = 1/5`, passing step `0` with `0 ≤ 1/4` and step `1` with
     `1/5 ≤ 1/4` before breaching at step `2` with `3/10 > 1/4`, while `macroZeroHarmKernel`
     certifies `0` harm forever).
   - Exact `1/8` sharpness for the `1/2`-contractive `paramLeakyHarmKernel` family (not claimed
     unconditionally for arbitrary kernels): `leakyHarmOrbit`, `leakyHarmOrbit_eq`,
     `paramLeakyHarmKernel`, `paramLeakyHarmKernel_orbit_eq`,
     `harm_leakage_safe_of_le_one_eighth`, `harm_leakage_strictly_breaches_of_gt_one_eighth`,
     `harm_leakage_threshold_sharp_iff` (`(∀ n, leakyHarmOrbit δ n ≤ 1/4) ↔ δ ≤ 1/8`), and
     `paramLeakyHarmKernel_viability_iff` (`Viability.Kernel ... (minoritySafe (1/4)) (diracDist false) ↔ δ ≤ 1/8`).

Every declaration depends only on Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`, zero `private`, zero `lemma`/`class`/unnamed `instance`,
and zero forbidden market words.
-/

namespace OpenConcern.ReplicatorThresholds

open scoped BigOperators
open ObservationalFidelity
open UniversalKernel
open OpenOntology.ContinuousCondensation

/-! ## Helpers: Geometric Decay & Discrete Replicator Step -/

/-- Any geometric sequence `ρ ^ n * C` with `0 ≤ ρ < 1` and `0 ≤ C` eventually falls below
every positive threshold `ε > 0`. -/
theorem geom_pow_eventually_lt {ρ C : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ρ ^ n * C < ε := by
  intro ε hε
  by_cases hρZero : ρ = 0
  · refine ⟨1, fun n hn => ?_⟩
    have hPow : ρ ^ n = 0 := by
      rw [hρZero, zero_pow (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))]
    rw [hPow, zero_mul]
    exact hε
  · have hρPos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρZero)
    let r : ℝ := 1 / ρ - 1
    have hrPos : 0 < r := by
      dsimp only [r]
      have hGt : (1 : ℝ) < 1 / ρ := (one_lt_div hρPos).mpr hρ1
      linarith
    have hOnePlus : (1 + r) * ρ = 1 := by
      dsimp only [r]
      field_simp [hρPos.ne']
      ring
    have hBern : ∀ m : ℕ, 1 + (m : ℝ) * r ≤ (1 + r) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]
        push_cast
        have hNonneg : 0 ≤ (m : ℝ) * r * r :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hrPos.le) hrPos.le
        nlinarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((C / ε) / r)
    refine ⟨N, fun n hn => ?_⟩
    have hNReal : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hDenPos : 0 < 1 + (n : ℝ) * r := by
      have hNr : 0 ≤ (n : ℝ) * r := mul_nonneg (Nat.cast_nonneg n) hrPos.le
      linarith
    have hProdLe : (1 + (n : ℝ) * r) * ρ ^ n ≤ 1 := by
      have hPowNonneg : 0 ≤ ρ ^ n := pow_nonneg hρ0 n
      calc
        (1 + (n : ℝ) * r) * ρ ^ n
            ≤ (1 + r) ^ n * ρ ^ n := mul_le_mul_of_nonneg_right (hBern n) hPowNonneg
        _ = ((1 + r) * ρ) ^ n := (mul_pow (1 + r) ρ n).symm
        _ = 1 := by rw [hOnePlus, one_pow]
    have hRhoBound : ρ ^ n ≤ 1 / (1 + (n : ℝ) * r) := by
      rw [le_div_iff₀ hDenPos]
      linarith
    have hStrictDen : C / ε < 1 + (n : ℝ) * r := by
      have h1 : C / ε < (N : ℝ) * r := (div_lt_iff₀ hrPos).mp hN
      have h2 : (N : ℝ) * r ≤ (n : ℝ) * r := mul_le_mul_of_nonneg_right hNReal hrPos.le
      linarith
    have h1 : ρ ^ n * C ≤ C / (1 + (n : ℝ) * r) := by
      calc
        ρ ^ n * C ≤ (1 / (1 + (n : ℝ) * r)) * C := mul_le_mul_of_nonneg_right hRhoBound hC
        _ = C / (1 + (n : ℝ) * r) := by ring
    have h2 : C / (1 + (n : ℝ) * r) < ε := by
      rw [div_lt_iff₀ hDenPos]
      have h3 : C < (1 + (n : ℝ) * r) * ε := (div_lt_iff₀ hε).mp hStrictDen
      linarith
    linarith

/-- Discrete-time Wright-Fisher / replicator frequency update for wide-concern share `x`
with wide return `wW` and narrow return `wN`. -/
noncomputable def replicatorStep (wW wN x : ℝ) : ℝ :=
  x * wW / (x * wW + (1 - x) * wN)

theorem replicatorStep_denom_pos {wW wN x : ℝ} (hwW : 0 < wW) (hwN : 0 < wN)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 < x * wW + (1 - x) * wN := by
  by_cases hxZero : x = 0
  · subst hxZero
    linarith
  · have hxPos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxZero)
    have h1 : 0 < x * wW := mul_pos hxPos hwW
    have h2 : 0 ≤ (1 - x) * wN := mul_nonneg (sub_nonneg.mpr hx1) hwN.le
    linarith

theorem replicatorStep_mem_Ioo {wW wN x : ℝ} (hwW : 0 < wW) (hwN : 0 < wN)
    (hx0 : 0 < x) (hx1 : x < 1) :
    0 < replicatorStep wW wN x ∧ replicatorStep wW wN x < 1 := by
  have hDen : 0 < x * wW + (1 - x) * wN := replicatorStep_denom_pos hwW hwN hx0.le hx1.le
  have hNum : 0 < x * wW := mul_pos hx0 hwW
  have hGap : 0 < (1 - x) * wN := mul_pos (sub_pos.mpr hx1) hwN
  refine ⟨div_pos hNum hDen, ?_⟩
  unfold replicatorStep
  rw [div_lt_one hDen]
  linarith

theorem one_sub_replicatorStep {wW wN x : ℝ} (hd : x * wW + (1 - x) * wN ≠ 0) :
    1 - replicatorStep wW wN x = (1 - x) * wN / (x * wW + (1 - x) * wN) := by
  unfold replicatorStep
  field_simp [hd]
  ring

theorem replicatorStep_sub_self {wW wN x : ℝ} (hd : x * wW + (1 - x) * wN ≠ 0) :
    replicatorStep wW wN x - x = x * (1 - x) * (wW - wN) / (x * wW + (1 - x) * wN) := by
  unfold replicatorStep
  field_simp [hd]
  ring

theorem replicatorStep_odds {wW wN x : ℝ} (hwW : 0 < wW) (hwN : 0 < wN)
    (hx0 : 0 < x) (hx1 : x < 1) :
    replicatorStep wW wN x / (1 - replicatorStep wW wN x) = (wW / wN) * (x / (1 - x)) := by
  have hDen : x * wW + (1 - x) * wN ≠ 0 := (replicatorStep_denom_pos hwW hwN hx0.le hx1.le).ne'
  rw [one_sub_replicatorStep hDen]
  unfold replicatorStep
  have hOneSub : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
  field_simp [hDen, hwN.ne', hOneSub]

theorem replicatorStep_invOdds {wW wN x : ℝ} (hwW : 0 < wW) (hwN : 0 < wN)
    (hx0 : 0 < x) (hx1 : x < 1) :
    (1 - replicatorStep wW wN x) / replicatorStep wW wN x = (wN / wW) * ((1 - x) / x) := by
  have hDen : x * wW + (1 - x) * wN ≠ 0 := (replicatorStep_denom_pos hwW hwN hx0.le hx1.le).ne'
  rw [one_sub_replicatorStep hDen]
  unfold replicatorStep
  field_simp [hDen, hwW.ne', hx0.ne']

theorem replicatorStep_zero (wW wN : ℝ) :
    replicatorStep wW wN 0 = 0 := by
  unfold replicatorStep
  simp

theorem replicatorStep_one {wW wN : ℝ} (hwW : wW ≠ 0) :
    replicatorStep wW wN 1 = 1 := by
  unfold replicatorStep
  simp [hwW]

/-! ## Section 1: Assortment- & Reciprocal-Gate Replicator Threshold -/

/-- Parameters of a two-type population with baseline return `w₀`, cooperative return `b ≥ 0`,
protective outlay `c ≥ 0` (`c < w₀`), structural assortment `r ∈ [0, 1]`, and reciprocal-gate
coupling `q ∈ [0, 1]`. -/
structure AssortmentParams where
  w₀ : ℝ
  b : ℝ
  c : ℝ
  r : ℝ
  q : ℝ
  hb : 0 ≤ b
  hc : 0 ≤ c
  hw₀ : c < w₀
  hr0 : 0 ≤ r
  hr1 : r ≤ 1
  hq0 : 0 ≤ q
  hq1 : q ≤ 1

/-- Effective positive coupling combining structural assortment `r` and reciprocal-gate
coupling `q` on unassorted encounters: `r + (1 - r) * q = 1 - (1 - r) * (1 - q)`. -/
def effectiveCoupling (P : AssortmentParams) : ℝ :=
  P.r + (1 - P.r) * P.q

theorem effectiveCoupling_nonneg (P : AssortmentParams) : 0 ≤ effectiveCoupling P := by
  unfold effectiveCoupling
  have h1 : 0 ≤ (1 - P.r) * P.q := mul_nonneg (sub_nonneg.mpr P.hr1) P.hq0
  linarith [P.hr0]

theorem effectiveCoupling_le_one (P : AssortmentParams) : effectiveCoupling P ≤ 1 := by
  unfold effectiveCoupling
  have h1 : (1 - P.r) * P.q ≤ (1 - P.r) * 1 := mul_le_mul_of_nonneg_left P.hq1 (sub_nonneg.mpr P.hr1)
  linarith

/-- Expected return to wide-concern agents at population share `x`. -/
def wideReturn (P : AssortmentParams) (x : ℝ) : ℝ :=
  P.w₀ - P.c + (effectiveCoupling P + (1 - effectiveCoupling P) * x) * P.b

/-- Expected return to narrow agents at population share `x`. -/
def narrowReturn (P : AssortmentParams) (x : ℝ) : ℝ :=
  P.w₀ + (1 - effectiveCoupling P) * x * P.b

/-- Constant frequency-independent fitness advantage `(r + (1 - r) * q) * b - c`. -/
def assortAdvantage (P : AssortmentParams) : ℝ :=
  effectiveCoupling P * P.b - P.c

theorem wideReturn_pos (P : AssortmentParams) {x : ℝ} (hx0 : 0 ≤ x) :
    0 < wideReturn P x := by
  unfold wideReturn
  have hEff0 : 0 ≤ effectiveCoupling P := effectiveCoupling_nonneg P
  have hEff1 : 0 ≤ 1 - effectiveCoupling P := sub_nonneg.mpr (effectiveCoupling_le_one P)
  have hTerm : 0 ≤ (effectiveCoupling P + (1 - effectiveCoupling P) * x) * P.b :=
    mul_nonneg (add_nonneg hEff0 (mul_nonneg hEff1 hx0)) P.hb
  linarith [P.hw₀]

theorem narrowReturn_pos (P : AssortmentParams) {x : ℝ} (hx0 : 0 ≤ x) :
    0 < narrowReturn P x := by
  unfold narrowReturn
  have hEff1 : 0 ≤ 1 - effectiveCoupling P := sub_nonneg.mpr (effectiveCoupling_le_one P)
  have hTerm : 0 ≤ (1 - effectiveCoupling P) * x * P.b :=
    mul_nonneg (mul_nonneg hEff1 hx0) P.hb
  linarith [P.hw₀, P.hc]

theorem wideReturn_sub_narrowReturn (P : AssortmentParams) (x : ℝ) :
    wideReturn P x - narrowReturn P x = assortAdvantage P := by
  unfold wideReturn narrowReturn assortAdvantage
  ring

/-- One-step assortment/reciprocal-gate replicator update on wide-concern share `x`. -/
noncomputable def assortStep (P : AssortmentParams) (x : ℝ) : ℝ :=
  replicatorStep (wideReturn P x) (narrowReturn P x) x

/-- `n`-step orbit of wide-concern frequency under `assortStep P`. -/
noncomputable def assortOrbit (P : AssortmentParams) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => assortStep P (assortOrbit P x₀ n)

theorem assortOrbit_mem_Ioo (P : AssortmentParams) {x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ < 1) :
    ∀ n : ℕ, 0 < assortOrbit P x₀ n ∧ assortOrbit P x₀ n < 1
  | 0 => ⟨hx0, hx1⟩
  | n + 1 => by
    obtain ⟨h0, h1⟩ := assortOrbit_mem_Ioo P hx0 hx1 n
    exact replicatorStep_mem_Ioo (wideReturn_pos P h0.le) (narrowReturn_pos P h0.le) h0 h1

/-- **Exact Assortment / Reciprocal-Gate Drift Trichotomy (`assort_phase_drift_sign_iff`):**
For every interior share `x ∈ (0, 1)`, one-step drift `assortStep P x` vs `x` obeys the exact
`< / = / >` trichotomy around `effectiveCoupling P * P.b` vs `P.c`. -/
theorem assort_phase_drift_sign_iff (P : AssortmentParams) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (assortStep P x < x ↔ effectiveCoupling P * P.b < P.c) ∧
    (assortStep P x = x ↔ effectiveCoupling P * P.b = P.c) ∧
    (x < assortStep P x ↔ P.c < effectiveCoupling P * P.b) := by
  have hwW : 0 < wideReturn P x := wideReturn_pos P hx0.le
  have hwN : 0 < narrowReturn P x := narrowReturn_pos P hx0.le
  have hDen : 0 < x * wideReturn P x + (1 - x) * narrowReturn P x :=
    replicatorStep_denom_pos hwW hwN hx0.le hx1.le
  have hDiff : assortStep P x - x =
      x * (1 - x) * (effectiveCoupling P * P.b - P.c) /
        (x * wideReturn P x + (1 - x) * narrowReturn P x) := by
    unfold assortStep
    rw [replicatorStep_sub_self hDen.ne', wideReturn_sub_narrowReturn, assortAdvantage]
  have hFacPos : 0 < x * (1 - x) := mul_pos hx0 (sub_pos.mpr hx1)
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_neg, hDiff, div_lt_iff₀ hDen, zero_mul]
    constructor <;> intro h <;> nlinarith
  · rw [← sub_eq_zero, hDiff, div_eq_zero_iff]
    constructor
    · rintro (hNum | hD)
      · rcases mul_eq_zero.mp hNum with hF | hAdv
        · linarith
        · exact sub_eq_zero.mp hAdv
      · exact absurd hD hDen.ne'
    · intro hEq
      left
      rw [sub_eq_zero.mpr hEq, mul_zero]
  · rw [← sub_pos, hDiff, lt_div_iff₀ hDen, zero_mul]
    constructor <;> intro h <;> nlinarith

/-- **Share decays to `0` below the coupling threshold (`assortOrbit_to_zero_of_coupling_lt`):**
For the two-type replicator step `assortStep P` with prestated returns, whenever
`effectiveCoupling P * P.b < P.c`, the share `assortOrbit P x₀ n` from any `x₀ ∈ (0, 1)` obeys a
uniform geometric bound `ρ ^ n * (x₀ / (1 - x₀))` with `ρ ∈ (0, 1)` and falls below every
`ε > 0`. -/
theorem assortOrbit_to_zero_of_coupling_lt (P : AssortmentParams) {x₀ : ℝ}
    (hx0 : 0 < x₀) (hx1 : x₀ < 1) (hSub : effectiveCoupling P * P.b < P.c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      (∀ n : ℕ, 0 < assortOrbit P x₀ n ∧ assortOrbit P x₀ n ≤ ρ ^ n * (x₀ / (1 - x₀))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → assortOrbit P x₀ n < ε) := by
  let Δ : ℝ := P.c - effectiveCoupling P * P.b
  have hΔPos : 0 < Δ := sub_pos.mpr hSub
  have hMaxPos : 0 < P.w₀ + P.b := by linarith [P.hw₀, P.hc, P.hb]
  let ρ : ℝ := 1 - Δ / (P.w₀ + P.b)
  have hEff0 : 0 ≤ effectiveCoupling P := effectiveCoupling_nonneg P
  have hEff1 : effectiveCoupling P ≤ 1 := effectiveCoupling_le_one P
  have hΔLt : Δ < P.w₀ + P.b := by
    dsimp only [Δ]
    have hEffB : 0 ≤ effectiveCoupling P * P.b := mul_nonneg hEff0 P.hb
    linarith [P.hw₀, P.hb]
  have hρPos : 0 < ρ := by
    dsimp only [ρ]
    have hDivLt : Δ / (P.w₀ + P.b) < 1 := (div_lt_one hMaxPos).mpr hΔLt
    linarith
  have hρLtOne : ρ < 1 := by
    dsimp only [ρ]
    have hDivPos : 0 < Δ / (P.w₀ + P.b) := div_pos hΔPos hMaxPos
    linarith
  have hRatio : ∀ x : ℝ, 0 < x → x < 1 → wideReturn P x / narrowReturn P x ≤ ρ := by
    intro x h0 h1
    have hwN : 0 < narrowReturn P x := narrowReturn_pos P h0.le
    have hSubEq : wideReturn P x = narrowReturn P x - Δ := by
      have h := wideReturn_sub_narrowReturn P x
      dsimp only [Δ, assortAdvantage] at h ⊢
      linarith
    have hLeMax : narrowReturn P x ≤ P.w₀ + P.b := by
      unfold narrowReturn
      have hProd : (1 - effectiveCoupling P) * x ≤ 1 := by nlinarith
      have hMul : (1 - effectiveCoupling P) * x * P.b ≤ 1 * P.b :=
        mul_le_mul_of_nonneg_right hProd P.hb
      linarith
    have hFrac : Δ / (P.w₀ + P.b) ≤ Δ / narrowReturn P x :=
      div_le_div_of_nonneg_left hΔPos.le hwN hLeMax
    have hSplit : wideReturn P x / narrowReturn P x = 1 - Δ / narrowReturn P x := by
      rw [hSubEq, sub_div, div_self hwN.ne']
    dsimp only [ρ]
    linarith
  have hOdds : ∀ n : ℕ,
      assortOrbit P x₀ n / (1 - assortOrbit P x₀ n) ≤ ρ ^ n * (x₀ / (1 - x₀)) := by
    intro n
    induction n with
    | zero => simp [assortOrbit]
    | succ n ih =>
      obtain ⟨hn0, hn1⟩ := assortOrbit_mem_Ioo P hx0 hx1 n
      dsimp only [assortOrbit, assortStep]
      rw [replicatorStep_odds (wideReturn_pos P hn0.le) (narrowReturn_pos P hn0.le) hn0 hn1]
      have hOddsNonneg : 0 ≤ assortOrbit P x₀ n / (1 - assortOrbit P x₀ n) :=
        div_nonneg hn0.le (sub_pos.mpr hn1).le
      calc
        wideReturn P (assortOrbit P x₀ n) / narrowReturn P (assortOrbit P x₀ n) *
            (assortOrbit P x₀ n / (1 - assortOrbit P x₀ n))
            ≤ ρ * (assortOrbit P x₀ n / (1 - assortOrbit P x₀ n)) :=
          mul_le_mul_of_nonneg_right (hRatio _ hn0 hn1) hOddsNonneg
        _ ≤ ρ * (ρ ^ n * (x₀ / (1 - x₀))) := mul_le_mul_of_nonneg_left ih hρPos.le
        _ = ρ ^ (n + 1) * (x₀ / (1 - x₀)) := by rw [pow_succ', mul_assoc]
  have hBound : ∀ n : ℕ,
      0 < assortOrbit P x₀ n ∧ assortOrbit P x₀ n ≤ ρ ^ n * (x₀ / (1 - x₀)) := by
    intro n
    obtain ⟨hn0, hn1⟩ := assortOrbit_mem_Ioo P hx0 hx1 n
    have hLeOdds : assortOrbit P x₀ n ≤ assortOrbit P x₀ n / (1 - assortOrbit P x₀ n) := by
      rw [le_div_iff₀ (sub_pos.mpr hn1)]
      nlinarith
    exact ⟨hn0, le_trans hLeOdds (hOdds n)⟩
  refine ⟨ρ, hρPos, hρLtOne, hBound, fun ε hε => ?_⟩
  have hC : 0 ≤ x₀ / (1 - x₀) := div_nonneg hx0.le (sub_pos.mpr hx1).le
  obtain ⟨N, hN⟩ := geom_pow_eventually_lt hρPos.le hρLtOne hC ε hε
  exact ⟨N, fun n hn => lt_of_le_of_lt (hBound n).2 (hN n hn)⟩

/-- **Share converges to `1` above the coupling threshold
(`assortOrbit_kernel_to_one_of_lt_coupling`):**
For the two-type replicator step `assortStep P` with prestated returns, whenever
`P.c < effectiveCoupling P * P.b`, the share starting from ANY `x₀ ∈ (0, 1)` stays inside `Becoming.Viability.Kernel (detProcess (assortStep P)) (fun x => x₀ ≤ x ∧ x < 1) x₀`
and converges geometrically to `1` (`1 - x_n ≤ σ ^ n * ((1 - x₀) / x₀)`). -/
theorem assortOrbit_kernel_to_one_of_lt_coupling (P : AssortmentParams) {x₀ : ℝ}
    (hx0 : 0 < x₀) (hx1 : x₀ < 1) (hSuper : P.c < effectiveCoupling P * P.b) :
    Becoming.Viability.Kernel (detProcess (assortStep P)) (fun x => x₀ ≤ x ∧ x < 1) x₀ ∧
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧
      (∀ n : ℕ, assortOrbit P x₀ n < 1 ∧ 1 - assortOrbit P x₀ n ≤ σ ^ n * ((1 - x₀) / x₀)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 - ε < assortOrbit P x₀ n) := by
  have hCert : Becoming.Viability.Certificate (detProcess (assortStep P))
      (fun x => x₀ ≤ x ∧ x < 1) (fun x => x₀ ≤ x ∧ x < 1) := by
    refine ⟨fun _ hx => hx, fun s _ t hStep hs => ?_⟩
    subst hStep
    have hsPos : 0 < s := lt_of_lt_of_le hx0 hs.1
    have hInc : s < assortStep P s := (assort_phase_drift_sign_iff P hsPos hs.2).2.2.mpr hSuper
    have hIoo := replicatorStep_mem_Ioo (wideReturn_pos P hsPos.le) (narrowReturn_pos P hsPos.le) hsPos hs.2
    exact ⟨le_trans hs.1 hInc.le, hIoo.2⟩
  have hKernel : Becoming.Viability.Kernel (detProcess (assortStep P))
      (fun x => x₀ ≤ x ∧ x < 1) x₀ :=
    hCert.kernel ⟨le_rfl, hx1⟩
  let Δ : ℝ := effectiveCoupling P * P.b - P.c
  have hΔPos : 0 < Δ := sub_pos.mpr hSuper
  have hMaxPos : 0 < P.w₀ - P.c + P.b := by linarith [P.hw₀, P.hb]
  let σ : ℝ := 1 - Δ / (P.w₀ - P.c + P.b)
  have hEff1 : effectiveCoupling P ≤ 1 := effectiveCoupling_le_one P
  have hΔLt : Δ < P.w₀ - P.c + P.b := by
    dsimp only [Δ]
    have hEffB : effectiveCoupling P * P.b ≤ 1 * P.b := mul_le_mul_of_nonneg_right hEff1 P.hb
    linarith [P.hw₀, P.hc]
  have hσPos : 0 < σ := by
    dsimp only [σ]
    have hDivLt : Δ / (P.w₀ - P.c + P.b) < 1 := (div_lt_one hMaxPos).mpr hΔLt
    linarith
  have hσLtOne : σ < 1 := by
    dsimp only [σ]
    have hDivPos : 0 < Δ / (P.w₀ - P.c + P.b) := div_pos hΔPos hMaxPos
    linarith
  have hRatio : ∀ x : ℝ, 0 < x → x < 1 → narrowReturn P x / wideReturn P x ≤ σ := by
    intro x h0 h1
    have hwW : 0 < wideReturn P x := wideReturn_pos P h0.le
    have hSubEq : narrowReturn P x = wideReturn P x - Δ := by
      have h := wideReturn_sub_narrowReturn P x
      dsimp only [Δ, assortAdvantage] at h ⊢
      linarith
    have hLeMax : wideReturn P x ≤ P.w₀ - P.c + P.b := by
      unfold wideReturn
      have hCoef : effectiveCoupling P + (1 - effectiveCoupling P) * x ≤ 1 := by
        have h1e : 0 ≤ 1 - effectiveCoupling P := sub_nonneg.mpr hEff1
        nlinarith
      have hMul : (effectiveCoupling P + (1 - effectiveCoupling P) * x) * P.b ≤ 1 * P.b :=
        mul_le_mul_of_nonneg_right hCoef P.hb
      linarith
    have hFrac : Δ / (P.w₀ - P.c + P.b) ≤ Δ / wideReturn P x :=
      div_le_div_of_nonneg_left hΔPos.le hwW hLeMax
    have hSplit : narrowReturn P x / wideReturn P x = 1 - Δ / wideReturn P x := by
      rw [hSubEq, sub_div, div_self hwW.ne']
    dsimp only [σ]
    linarith
  have hInvOdds : ∀ n : ℕ,
      (1 - assortOrbit P x₀ n) / assortOrbit P x₀ n ≤ σ ^ n * ((1 - x₀) / x₀) := by
    intro n
    induction n with
    | zero => simp [assortOrbit]
    | succ n ih =>
      obtain ⟨hn0, hn1⟩ := assortOrbit_mem_Ioo P hx0 hx1 n
      dsimp only [assortOrbit, assortStep]
      rw [replicatorStep_invOdds (wideReturn_pos P hn0.le) (narrowReturn_pos P hn0.le) hn0 hn1]
      have hNonneg : 0 ≤ (1 - assortOrbit P x₀ n) / assortOrbit P x₀ n :=
        div_nonneg (sub_pos.mpr hn1).le hn0.le
      calc
        narrowReturn P (assortOrbit P x₀ n) / wideReturn P (assortOrbit P x₀ n) *
            ((1 - assortOrbit P x₀ n) / assortOrbit P x₀ n)
            ≤ σ * ((1 - assortOrbit P x₀ n) / assortOrbit P x₀ n) :=
          mul_le_mul_of_nonneg_right (hRatio _ hn0 hn1) hNonneg
        _ ≤ σ * (σ ^ n * ((1 - x₀) / x₀)) := mul_le_mul_of_nonneg_left ih hσPos.le
        _ = σ ^ (n + 1) * ((1 - x₀) / x₀) := by rw [pow_succ', mul_assoc]
  have hBound : ∀ n : ℕ,
      assortOrbit P x₀ n < 1 ∧ 1 - assortOrbit P x₀ n ≤ σ ^ n * ((1 - x₀) / x₀) := by
    intro n
    obtain ⟨hn0, hn1⟩ := assortOrbit_mem_Ioo P hx0 hx1 n
    have hLeInv : 1 - assortOrbit P x₀ n ≤ (1 - assortOrbit P x₀ n) / assortOrbit P x₀ n := by
      rw [le_div_iff₀ hn0]
      nlinarith
    exact ⟨hn1, le_trans hLeInv (hInvOdds n)⟩
  refine ⟨hKernel, σ, hσPos, hσLtOne, hBound, fun ε hε => ?_⟩
  have hC : 0 ≤ (1 - x₀) / x₀ := div_nonneg (sub_pos.mpr hx1).le hx0.le
  obtain ⟨N, hN⟩ := geom_pow_eventually_lt hσPos.le hσLtOne hC ε hε
  exact ⟨N, fun n hn => by linarith [(hBound n).2, hN n hn]⟩

/-- Concrete subcritical witness: `w₀ = 2, b = 3, c = 1, r = 1/5, q = 0` gives `r_eff * b = 3/5 < 1`. -/
noncomputable def subcriticalAssortWitness : AssortmentParams where
  w₀ := 2
  b := 3
  c := 1
  r := 1 / 5
  q := 0
  hb := by norm_num
  hc := by norm_num
  hw₀ := by norm_num
  hr0 := by norm_num
  hr1 := by norm_num
  hq0 := by norm_num
  hq1 := by norm_num

/-- Concrete supercritical witness: raising only the reciprocal gate `q = 0 → 1/4` with the same
`w₀ = 2, b = 3, c = 1, r = 1/5` flips `r_eff * b = 3/5 < 1` to `6/5 > 1`. -/
noncomputable def supercriticalAssortWitness : AssortmentParams where
  w₀ := 2
  b := 3
  c := 1
  r := 1 / 5
  q := 1 / 4
  hb := by norm_num
  hc := by norm_num
  hw₀ := by norm_num
  hr0 := by norm_num
  hr1 := by norm_num
  hq0 := by norm_num
  hq1 := by norm_num

/-- **Rational Assortment Threshold-Crossing Witness (`assortment_threshold_crossing_witness`):**
At identical `(w₀, b, c, r) = (2, 3, 1, 1/5)`, `q = 0` yields `3/5 < 1` (vanishing from every
interior start) while `q = 1/4` yields `6/5 > 1` (eternal `Viability.Kernel` and convergence to `1`
from every interior start). -/
theorem assortment_threshold_crossing_witness :
    effectiveCoupling subcriticalAssortWitness * subcriticalAssortWitness.b = 3 / 5 ∧
    effectiveCoupling subcriticalAssortWitness * subcriticalAssortWitness.b <
      subcriticalAssortWitness.c ∧
    effectiveCoupling supercriticalAssortWitness * supercriticalAssortWitness.b = 6 / 5 ∧
    supercriticalAssortWitness.c <
      effectiveCoupling supercriticalAssortWitness * supercriticalAssortWitness.b ∧
    (∀ x₀ : ℝ, 0 < x₀ → x₀ < 1 →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        assortOrbit subcriticalAssortWitness x₀ n < ε) ∧
    (∀ x₀ : ℝ, 0 < x₀ → x₀ < 1 →
      Becoming.Viability.Kernel (detProcess (assortStep supercriticalAssortWitness))
        (fun x => x₀ ≤ x ∧ x < 1) x₀ ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        1 - ε < assortOrbit supercriticalAssortWitness x₀ n) := by
  have hSubVal : effectiveCoupling subcriticalAssortWitness * subcriticalAssortWitness.b = 3 / 5 := by
    norm_num [effectiveCoupling, subcriticalAssortWitness]
  have hSubLt : effectiveCoupling subcriticalAssortWitness * subcriticalAssortWitness.b <
      subcriticalAssortWitness.c := by
    rw [hSubVal]; norm_num [subcriticalAssortWitness]
  have hSupVal : effectiveCoupling supercriticalAssortWitness * supercriticalAssortWitness.b = 6 / 5 := by
    norm_num [effectiveCoupling, supercriticalAssortWitness]
  have hSupGt : supercriticalAssortWitness.c <
      effectiveCoupling supercriticalAssortWitness * supercriticalAssortWitness.b := by
    rw [hSupVal]; norm_num [supercriticalAssortWitness]
  refine ⟨hSubVal, hSubLt, hSupVal, hSupGt, ?_, ?_⟩
  · intro x₀ hx0 hx1
    obtain ⟨_, _, _, _, hVan⟩ := assortOrbit_to_zero_of_coupling_lt subcriticalAssortWitness hx0 hx1 hSubLt
    exact hVan
  · intro x₀ hx0 hx1
    obtain ⟨hK, _, _, _, _, hConv⟩ :=
      assortOrbit_kernel_to_one_of_lt_coupling supercriticalAssortWitness hx0 hx1 hSupGt
    exact ⟨hK, hConv⟩

/-! ## Section 2: Bistable Synergy / Critical-Mass Tipping Point & Hysteresis -/

/-- Parameters of a bistable synergy population where wide-concern return grows linearly with
wide-concern density `x` (`w_W(x) = w₀ + b₀ + s * x - c`, `w_N(x) = w₀`), with subcritical solo
return `b₀ < c` and supercritical collective return `c < b₀ + s`. -/
structure BistableSynergyParams where
  w₀ : ℝ
  b₀ : ℝ
  s : ℝ
  c : ℝ
  hb₀ : 0 ≤ b₀
  hs : 0 < s
  hw₀ : 0 < w₀
  hcw : c < w₀ + b₀
  hSubCrit : b₀ < c
  hSuperCrit : c < b₀ + s

/-- Interior critical-mass tipping point `x* = (c - b₀) / s`. -/
noncomputable def tippingPoint (S : BistableSynergyParams) : ℝ :=
  (S.c - S.b₀) / S.s

theorem tippingPoint_mem_Ioo (S : BistableSynergyParams) :
    0 < tippingPoint S ∧ tippingPoint S < 1 := by
  unfold tippingPoint
  exact ⟨div_pos (sub_pos.mpr S.hSubCrit) S.hs, (div_lt_one S.hs).mpr (by linarith [S.hSuperCrit])⟩

/-- Wide-concern expected return at share `x` under bistable synergy. -/
def synergyWideReturn (S : BistableSynergyParams) (x : ℝ) : ℝ :=
  S.w₀ + S.b₀ + S.s * x - S.c

/-- Narrow baseline expected return under bistable synergy. -/
def synergyNarrowReturn (S : BistableSynergyParams) (_x : ℝ) : ℝ :=
  S.w₀

theorem synergyWideReturn_pos (S : BistableSynergyParams) {x : ℝ} (hx0 : 0 ≤ x) :
    0 < synergyWideReturn S x := by
  unfold synergyWideReturn
  have hSX : 0 ≤ S.s * x := mul_nonneg S.hs.le hx0
  linarith [S.hcw]

theorem synergyWideReturn_sub_narrowReturn (S : BistableSynergyParams) (x : ℝ) :
    synergyWideReturn S x - synergyNarrowReturn S x = S.s * (x - tippingPoint S) := by
  unfold synergyWideReturn synergyNarrowReturn tippingPoint
  field_simp [S.hs.ne']
  ring

/-- One-step replicator update for bistable synergy dynamics. -/
noncomputable def synergyStep (S : BistableSynergyParams) (x : ℝ) : ℝ :=
  replicatorStep (synergyWideReturn S x) (synergyNarrowReturn S x) x

/-- `n`-step orbit of wide-concern share under `synergyStep S`. -/
noncomputable def synergyOrbit (S : BistableSynergyParams) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => synergyStep S (synergyOrbit S x₀ n)

theorem synergyOrbit_mem_Ioo (S : BistableSynergyParams) {x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ < 1) :
    ∀ n : ℕ, 0 < synergyOrbit S x₀ n ∧ synergyOrbit S x₀ n < 1
  | 0 => ⟨hx0, hx1⟩
  | n + 1 => by
    obtain ⟨h0, h1⟩ := synergyOrbit_mem_Ioo S hx0 hx1 n
    exact replicatorStep_mem_Ioo (synergyWideReturn_pos S h0.le) S.hw₀ h0 h1

/-- **Two basins split at the tipping point (`synergyOrbit_two_basins_at_tippingPoint`):**
For the two-type replicator step `synergyStep S` with prestated returns:
1. `tippingPoint S ∈ (0, 1)` is an exact fixed point of `synergyStep S`.
2. *(Basin `0 < x₀ < x*`):* the share stays in `Viability.Kernel` on `(0, x₀]` and decays
   geometrically to `0`.
3. *(Basin `x* < x₀ < 1`):* the share stays in `Viability.Kernel` on `[x₀, 1)` and converges
   geometrically to `1`. -/
theorem synergyOrbit_two_basins_at_tippingPoint (S : BistableSynergyParams) :
    (0 < tippingPoint S ∧ tippingPoint S < 1) ∧
    synergyStep S (tippingPoint S) = tippingPoint S ∧
    (∀ x₀ : ℝ, 0 < x₀ → x₀ < tippingPoint S →
      Becoming.Viability.Kernel (detProcess (synergyStep S)) (fun x => 0 < x ∧ x ≤ x₀) x₀ ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
        (∀ n : ℕ, 0 < synergyOrbit S x₀ n ∧ synergyOrbit S x₀ n ≤ ρ ^ n * (x₀ / (1 - x₀))) ∧
        (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → synergyOrbit S x₀ n < ε)) ∧
    (∀ x₀ : ℝ, tippingPoint S < x₀ → x₀ < 1 →
      Becoming.Viability.Kernel (detProcess (synergyStep S)) (fun x => x₀ ≤ x ∧ x < 1) x₀ ∧
      ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧
        (∀ n : ℕ, synergyOrbit S x₀ n < 1 ∧ 1 - synergyOrbit S x₀ n ≤ σ ^ n * ((1 - x₀) / x₀)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 - ε < synergyOrbit S x₀ n)) := by
  obtain ⟨hTip0, hTip1⟩ := tippingPoint_mem_Ioo S
  have hFix : synergyStep S (tippingPoint S) = tippingPoint S := by
    have hDen : 0 < tippingPoint S * synergyWideReturn S (tippingPoint S) +
        (1 - tippingPoint S) * synergyNarrowReturn S (tippingPoint S) :=
      replicatorStep_denom_pos (synergyWideReturn_pos S hTip0.le) S.hw₀ hTip0.le hTip1.le
    have hSub : synergyStep S (tippingPoint S) - tippingPoint S = 0 := by
      unfold synergyStep
      rw [replicatorStep_sub_self hDen.ne', synergyWideReturn_sub_narrowReturn]
      simp
    exact sub_eq_zero.mp hSub
  refine ⟨⟨hTip0, hTip1⟩, hFix, ?_, ?_⟩
  · intro x₀ hx0 hxLt
    have hx1 : x₀ < 1 := lt_trans hxLt hTip1
    have hStepDec : ∀ x : ℝ, 0 < x → x ≤ x₀ → 0 < synergyStep S x ∧ synergyStep S x ≤ x := by
      intro x h0 hLe
      have hxLtTip : x < tippingPoint S := lt_of_le_of_lt hLe hxLt
      have hxLt1 : x < 1 := lt_trans hxLtTip hTip1
      have hwW : 0 < synergyWideReturn S x := synergyWideReturn_pos S h0.le
      have hDen : 0 < x * synergyWideReturn S x + (1 - x) * synergyNarrowReturn S x :=
        replicatorStep_denom_pos hwW S.hw₀ h0.le hxLt1.le
      have hIoo := replicatorStep_mem_Ioo hwW S.hw₀ h0 hxLt1
      have hDiff : synergyStep S x - x < 0 := by
        unfold synergyStep
        rw [replicatorStep_sub_self hDen.ne', synergyWideReturn_sub_narrowReturn]
        have hNumNeg : x * (1 - x) * (S.s * (x - tippingPoint S)) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos h0 (sub_pos.mpr hxLt1))
            (mul_neg_of_pos_of_neg S.hs (sub_neg.mpr hxLtTip))
        exact div_neg_of_neg_of_pos hNumNeg hDen
      exact ⟨hIoo.1, by linarith⟩
    have hCert : Becoming.Viability.Certificate (detProcess (synergyStep S))
        (fun x => 0 < x ∧ x ≤ x₀) (fun x => 0 < x ∧ x ≤ x₀) := by
      refine ⟨fun _ hx => hx, fun s _ t hStep hs => ?_⟩
      subst hStep
      obtain ⟨hPos, hDec⟩ := hStepDec s hs.1 hs.2
      exact ⟨hPos, le_trans hDec hs.2⟩
    have hKernel : Becoming.Viability.Kernel (detProcess (synergyStep S))
        (fun x => 0 < x ∧ x ≤ x₀) x₀ :=
      hCert.kernel ⟨hx0, le_rfl⟩
    have hOrbLe : ∀ n : ℕ, 0 < synergyOrbit S x₀ n ∧ synergyOrbit S x₀ n ≤ x₀ := by
      intro n
      induction n with
      | zero => exact ⟨hx0, le_rfl⟩
      | succ n ih =>
        obtain ⟨hPos, hDec⟩ := hStepDec _ ih.1 ih.2
        exact ⟨hPos, le_trans hDec ih.2⟩
    let ρ : ℝ := synergyWideReturn S x₀ / S.w₀
    have hwW0Pos : 0 < synergyWideReturn S x₀ := synergyWideReturn_pos S hx0.le
    have hwW0Lt : synergyWideReturn S x₀ < S.w₀ := by
      have hSub := synergyWideReturn_sub_narrowReturn S x₀
      unfold synergyNarrowReturn at hSub
      have hNeg : S.s * (x₀ - tippingPoint S) < 0 := mul_neg_of_pos_of_neg S.hs (sub_neg.mpr hxLt)
      linarith
    have hρPos : 0 < ρ := div_pos hwW0Pos S.hw₀
    have hρLtOne : ρ < 1 := (div_lt_one S.hw₀).mpr hwW0Lt
    have hOdds : ∀ n : ℕ,
        synergyOrbit S x₀ n / (1 - synergyOrbit S x₀ n) ≤ ρ ^ n * (x₀ / (1 - x₀)) := by
      intro n
      induction n with
      | zero => simp [synergyOrbit]
      | succ n ih =>
        obtain ⟨hn0, hnLe⟩ := hOrbLe n
        have hn1 : synergyOrbit S x₀ n < 1 := lt_of_le_of_lt hnLe hx1
        dsimp only [synergyOrbit, synergyStep]
        rw [replicatorStep_odds (synergyWideReturn_pos S hn0.le)
          (show 0 < synergyNarrowReturn S (synergyOrbit S x₀ n) from S.hw₀) hn0 hn1]
        have hMono : synergyWideReturn S (synergyOrbit S x₀ n) ≤ synergyWideReturn S x₀ := by
          unfold synergyWideReturn
          nlinarith [S.hs]
        have hRatio : synergyWideReturn S (synergyOrbit S x₀ n) /
            synergyNarrowReturn S (synergyOrbit S x₀ n) ≤ ρ := by
          dsimp only [ρ, synergyNarrowReturn]
          exact div_le_div_of_nonneg_right hMono S.hw₀.le
        have hOddsNonneg : 0 ≤ synergyOrbit S x₀ n / (1 - synergyOrbit S x₀ n) :=
          div_nonneg hn0.le (sub_pos.mpr hn1).le
        calc
          synergyWideReturn S (synergyOrbit S x₀ n) / synergyNarrowReturn S (synergyOrbit S x₀ n) *
              (synergyOrbit S x₀ n / (1 - synergyOrbit S x₀ n))
              ≤ ρ * (synergyOrbit S x₀ n / (1 - synergyOrbit S x₀ n)) :=
            mul_le_mul_of_nonneg_right hRatio hOddsNonneg
          _ ≤ ρ * (ρ ^ n * (x₀ / (1 - x₀))) := mul_le_mul_of_nonneg_left ih hρPos.le
          _ = ρ ^ (n + 1) * (x₀ / (1 - x₀)) := by rw [pow_succ', mul_assoc]
    have hBound : ∀ n : ℕ,
        0 < synergyOrbit S x₀ n ∧ synergyOrbit S x₀ n ≤ ρ ^ n * (x₀ / (1 - x₀)) := by
      intro n
      obtain ⟨hn0, hn1⟩ := synergyOrbit_mem_Ioo S hx0 hx1 n
      have hLeOdds : synergyOrbit S x₀ n ≤ synergyOrbit S x₀ n / (1 - synergyOrbit S x₀ n) := by
        rw [le_div_iff₀ (sub_pos.mpr hn1)]
        nlinarith
      exact ⟨hn0, le_trans hLeOdds (hOdds n)⟩
    refine ⟨hKernel, ρ, hρPos, hρLtOne, hBound, fun ε hε => ?_⟩
    have hC : 0 ≤ x₀ / (1 - x₀) := div_nonneg hx0.le (sub_pos.mpr hx1).le
    obtain ⟨N, hN⟩ := geom_pow_eventually_lt hρPos.le hρLtOne hC ε hε
    exact ⟨N, fun n hn => lt_of_le_of_lt (hBound n).2 (hN n hn)⟩
  · intro x₀ hxGt hx1
    have hx0 : 0 < x₀ := lt_trans hTip0 hxGt
    have hStepInc : ∀ x : ℝ, x₀ ≤ x → x < 1 → x ≤ synergyStep S x ∧ synergyStep S x < 1 := by
      intro x hGe hLt1
      have hxGtTip : tippingPoint S < x := lt_of_lt_of_le hxGt hGe
      have hxPos : 0 < x := lt_trans hTip0 hxGtTip
      have hwW : 0 < synergyWideReturn S x := synergyWideReturn_pos S hxPos.le
      have hDen : 0 < x * synergyWideReturn S x + (1 - x) * synergyNarrowReturn S x :=
        replicatorStep_denom_pos hwW S.hw₀ hxPos.le hLt1.le
      have hIoo := replicatorStep_mem_Ioo hwW S.hw₀ hxPos hLt1
      have hDiff : 0 < synergyStep S x - x := by
        unfold synergyStep
        rw [replicatorStep_sub_self hDen.ne', synergyWideReturn_sub_narrowReturn]
        exact div_pos
          (mul_pos (mul_pos hxPos (sub_pos.mpr hLt1)) (mul_pos S.hs (sub_pos.mpr hxGtTip))) hDen
      exact ⟨by linarith, hIoo.2⟩
    have hCert : Becoming.Viability.Certificate (detProcess (synergyStep S))
        (fun x => x₀ ≤ x ∧ x < 1) (fun x => x₀ ≤ x ∧ x < 1) := by
      refine ⟨fun _ hx => hx, fun s _ t hStep hs => ?_⟩
      subst hStep
      obtain ⟨hInc, hLt1⟩ := hStepInc s hs.1 hs.2
      exact ⟨le_trans hs.1 hInc, hLt1⟩
    have hKernel : Becoming.Viability.Kernel (detProcess (synergyStep S))
        (fun x => x₀ ≤ x ∧ x < 1) x₀ :=
      hCert.kernel ⟨le_rfl, hx1⟩
    have hOrbGe : ∀ n : ℕ, x₀ ≤ synergyOrbit S x₀ n ∧ synergyOrbit S x₀ n < 1 := by
      intro n
      induction n with
      | zero => exact ⟨le_rfl, hx1⟩
      | succ n ih =>
        obtain ⟨hInc, hLt1⟩ := hStepInc _ ih.1 ih.2
        exact ⟨le_trans ih.1 hInc, hLt1⟩
    let σ : ℝ := S.w₀ / synergyWideReturn S x₀
    have hwW0Pos : 0 < synergyWideReturn S x₀ := synergyWideReturn_pos S hx0.le
    have hwW0Gt : S.w₀ < synergyWideReturn S x₀ := by
      have hSub := synergyWideReturn_sub_narrowReturn S x₀
      unfold synergyNarrowReturn at hSub
      have hPos : 0 < S.s * (x₀ - tippingPoint S) := mul_pos S.hs (sub_pos.mpr hxGt)
      linarith
    have hσPos : 0 < σ := div_pos S.hw₀ hwW0Pos
    have hσLtOne : σ < 1 := (div_lt_one hwW0Pos).mpr hwW0Gt
    have hInvOdds : ∀ n : ℕ,
        (1 - synergyOrbit S x₀ n) / synergyOrbit S x₀ n ≤ σ ^ n * ((1 - x₀) / x₀) := by
      intro n
      induction n with
      | zero => simp [synergyOrbit]
      | succ n ih =>
        obtain ⟨hnGe, hn1⟩ := hOrbGe n
        have hn0 : 0 < synergyOrbit S x₀ n := lt_of_lt_of_le hx0 hnGe
        dsimp only [synergyOrbit, synergyStep]
        rw [replicatorStep_invOdds (synergyWideReturn_pos S hn0.le)
          (show 0 < synergyNarrowReturn S (synergyOrbit S x₀ n) from S.hw₀) hn0 hn1]
        have hMono : synergyWideReturn S x₀ ≤ synergyWideReturn S (synergyOrbit S x₀ n) := by
          unfold synergyWideReturn
          nlinarith [S.hs]
        have hRatio : synergyNarrowReturn S (synergyOrbit S x₀ n) /
            synergyWideReturn S (synergyOrbit S x₀ n) ≤ σ := by
          dsimp only [σ, synergyNarrowReturn]
          exact div_le_div_of_nonneg_left S.hw₀.le hwW0Pos hMono
        have hNonneg : 0 ≤ (1 - synergyOrbit S x₀ n) / synergyOrbit S x₀ n :=
          div_nonneg (sub_pos.mpr hn1).le hn0.le
        calc
          synergyNarrowReturn S (synergyOrbit S x₀ n) / synergyWideReturn S (synergyOrbit S x₀ n) *
              ((1 - synergyOrbit S x₀ n) / synergyOrbit S x₀ n)
              ≤ σ * ((1 - synergyOrbit S x₀ n) / synergyOrbit S x₀ n) :=
            mul_le_mul_of_nonneg_right hRatio hNonneg
          _ ≤ σ * (σ ^ n * ((1 - x₀) / x₀)) := mul_le_mul_of_nonneg_left ih hσPos.le
          _ = σ ^ (n + 1) * ((1 - x₀) / x₀) := by rw [pow_succ', mul_assoc]
    have hBound : ∀ n : ℕ,
        synergyOrbit S x₀ n < 1 ∧ 1 - synergyOrbit S x₀ n ≤ σ ^ n * ((1 - x₀) / x₀) := by
      intro n
      obtain ⟨hn0, hn1⟩ := synergyOrbit_mem_Ioo S hx0 hx1 n
      have hLeInv : 1 - synergyOrbit S x₀ n ≤ (1 - synergyOrbit S x₀ n) / synergyOrbit S x₀ n := by
        rw [le_div_iff₀ hn0]
        nlinarith
      exact ⟨hn1, le_trans hLeInv (hInvOdds n)⟩
    refine ⟨hKernel, σ, hσPos, hσLtOne, hBound, fun ε hε => ?_⟩
    have hC : 0 ≤ (1 - x₀) / x₀ := div_nonneg (sub_pos.mpr hx1).le hx0.le
    obtain ⟨N, hN⟩ := geom_pow_eventually_lt hσPos.le hσLtOne hC ε hε
    exact ⟨N, fun n hn => by linarith [(hBound n).2, hN n hn]⟩

/-- **Bistable Hysteresis: the Basin Is Kept After the Parameter Returns (`bistable_hysteresis_basin_kept_after_parameter_return`):**
Given two synergy regimes `S_low, S_high` with `tippingPoint S_low < tippingPoint S_high` and any
initial share `x_init ∈ (tippingPoint S_low, tippingPoint S_high)`:
1. *(Downward temporary shock):* Under `S_low` alone, `x_init` converges to `1`; yet a finite
   temporary shock under `S_high` pushes `x_mid` below `tippingPoint S_low` so that restoring
   `S_low` STILL traps `x_mid` in the narrow-lock basin and collapses to `0`.
2. *(Upward temporary seeding):* Under `S_high` alone, `x_init` collapses to `0`; yet a finite
   temporary seed/subsidy window under `S_low` pushes `x_mid` above `tippingPoint S_high` so that
   raising parameters back to `S_high` STILL traps `x_mid` in eternal `Viability.Kernel` and
   converges to `1`. -/
theorem bistable_hysteresis_basin_kept_after_parameter_return (S_low S_high : BistableSynergyParams)
    {x_init : ℝ} (hLow : tippingPoint S_low < x_init) (hHigh : x_init < tippingPoint S_high) :
    (∃ T_shock : ℕ,
      let x_mid := synergyOrbit S_high x_init T_shock
      0 < x_mid ∧ x_mid < tippingPoint S_low ∧
      Becoming.Viability.Kernel (detProcess (synergyStep S_low))
        (fun x => 0 < x ∧ x ≤ x_mid) x_mid ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → synergyOrbit S_low x_mid n < ε) ∧
    (∃ T_seed : ℕ,
      let x_mid := synergyOrbit S_low x_init T_seed
      tippingPoint S_high < x_mid ∧ x_mid < 1 ∧
      Becoming.Viability.Kernel (detProcess (synergyStep S_high))
        (fun x => x_mid ≤ x ∧ x < 1) x_mid ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 - ε < synergyOrbit S_high x_mid n) := by
  have hLowTrans := synergyOrbit_two_basins_at_tippingPoint S_low
  have hHighTrans := synergyOrbit_two_basins_at_tippingPoint S_high
  have hInitPos : 0 < x_init := lt_trans hLowTrans.1.1 hLow
  have hInitLt1 : x_init < 1 := lt_trans hHigh hHighTrans.1.2
  refine ⟨?_, ?_⟩
  · obtain ⟨_, _, _, _, _, hHighVan⟩ := hHighTrans.2.2.1 x_init hInitPos hHigh
    obtain ⟨T_shock, hShock⟩ := hHighVan (tippingPoint S_low) hLowTrans.1.1
    let x_mid := synergyOrbit S_high x_init T_shock
    have hMidPos : 0 < x_mid := (synergyOrbit_mem_Ioo S_high hInitPos hInitLt1 T_shock).1
    have hMidLt : x_mid < tippingPoint S_low := hShock T_shock le_rfl
    obtain ⟨hKLow, _, _, _, _, hLowVan⟩ := hLowTrans.2.2.1 x_mid hMidPos hMidLt
    exact ⟨T_shock, hMidPos, hMidLt, hKLow, hLowVan⟩
  · obtain ⟨_, _, _, _, _, hLowConv⟩ := hLowTrans.2.2.2 x_init hLow hInitLt1
    have hGapPos : 0 < 1 - tippingPoint S_high := sub_pos.mpr hHighTrans.1.2
    obtain ⟨T_seed, hSeed⟩ := hLowConv (1 - tippingPoint S_high) hGapPos
    let x_mid := synergyOrbit S_low x_init T_seed
    have hMidGt : tippingPoint S_high < x_mid := by
      have h := hSeed T_seed le_rfl
      linarith
    have hMidLt1 : x_mid < 1 := (synergyOrbit_mem_Ioo S_low hInitPos hInitLt1 T_seed).2
    obtain ⟨hKHigh, _, _, _, _, hHighConv⟩ := hHighTrans.2.2.2 x_mid hMidGt hMidLt1
    exact ⟨T_seed, hMidGt, hMidLt1, hKHigh, hHighConv⟩

/-- Concrete bistable witness: `w₀ = 2, b₀ = 0, s = 3, c = 1` with tipping point `x* = 1/3`. -/
noncomputable def bistableWitness : BistableSynergyParams where
  w₀ := 2
  b₀ := 0
  s := 3
  c := 1
  hb₀ := by norm_num
  hs := by norm_num
  hw₀ := by norm_num
  hcw := by norm_num
  hSubCrit := by norm_num
  hSuperCrit := by norm_num

/-- Concrete low-outlay hysteresis witness: `w₀ = 3, b₀ = 0, s = 3, c = 1` (`x*_low = 1/3`). -/
noncomputable def hysteresisLowWitness : BistableSynergyParams where
  w₀ := 3
  b₀ := 0
  s := 3
  c := 1
  hb₀ := by norm_num
  hs := by norm_num
  hw₀ := by norm_num
  hcw := by norm_num
  hSubCrit := by norm_num
  hSuperCrit := by norm_num

/-- Concrete high-outlay hysteresis witness: `w₀ = 3, b₀ = 0, s = 3, c = 2` (`x*_high = 2/3`). -/
noncomputable def hysteresisHighWitness : BistableSynergyParams where
  w₀ := 3
  b₀ := 0
  s := 3
  c := 2
  hb₀ := by norm_num
  hs := by norm_num
  hw₀ := by norm_num
  hcw := by norm_num
  hSubCrit := by norm_num
  hSuperCrit := by norm_num

/-- **Concrete Rational Bistability & Hysteresis Witness (`bistable_rational_witness`):**
Verifies `tippingPoint bistableWitness = 1/3`, `tippingPoint hysteresisLowWitness = 1/3`,
`tippingPoint hysteresisHighWitness = 2/3`, split basin fates on `bistableWitness` (`1/4 → 0` vs
`1/2 → 1`), and two-way hysteresis at `x_init = 1/2 ∈ (1/3, 2/3)`. -/
theorem bistable_rational_witness :
    tippingPoint bistableWitness = 1 / 3 ∧
    tippingPoint hysteresisLowWitness = 1 / 3 ∧
    tippingPoint hysteresisHighWitness = 2 / 3 ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → synergyOrbit bistableWitness (1 / 4) n < ε) ∧
    (Becoming.Viability.Kernel (detProcess (synergyStep bistableWitness))
      (fun x => (1 / 2 : ℝ) ≤ x ∧ x < 1) (1 / 2) ∧
     ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 - ε < synergyOrbit bistableWitness (1 / 2) n) ∧
    (∃ T_shock : ℕ,
      let x_mid := synergyOrbit hysteresisHighWitness (1 / 2) T_shock
      0 < x_mid ∧ x_mid < 1 / 3 ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → synergyOrbit hysteresisLowWitness x_mid n < ε) ∧
    (∃ T_seed : ℕ,
      let x_mid := synergyOrbit hysteresisLowWitness (1 / 2) T_seed
      (2 / 3 : ℝ) < x_mid ∧ x_mid < 1 ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 - ε < synergyOrbit hysteresisHighWitness x_mid n) := by
  have hTipB : tippingPoint bistableWitness = 1 / 3 := by
    norm_num [tippingPoint, bistableWitness]
  have hTipL : tippingPoint hysteresisLowWitness = 1 / 3 := by
    norm_num [tippingPoint, hysteresisLowWitness]
  have hTipH : tippingPoint hysteresisHighWitness = 2 / 3 := by
    norm_num [tippingPoint, hysteresisHighWitness]
  have hBTrans := synergyOrbit_two_basins_at_tippingPoint bistableWitness
  obtain ⟨_, _, _, _, _, hBVan⟩ := hBTrans.2.2.1 (1 / 4) (by norm_num) (by rw [hTipB]; norm_num)
  obtain ⟨hBK, _, _, _, _, hBConv⟩ := hBTrans.2.2.2 (1 / 2) (by rw [hTipB]; norm_num) (by norm_num)
  obtain ⟨⟨T_shock, hS0, hSLt, _, hSVan⟩, ⟨T_seed, hEGt, hELt1, _, hEConv⟩⟩ :=
    bistable_hysteresis_basin_kept_after_parameter_return hysteresisLowWitness hysteresisHighWitness
      (x_init := (1 / 2 : ℝ))
      (by rw [hTipL]; norm_num) (by rw [hTipH]; norm_num)
  rw [hTipL] at hSLt
  rw [hTipH] at hEGt
  exact ⟨hTipB, hTipL, hTipH, hBVan, ⟨hBK, hBConv⟩, ⟨T_shock, hS0, hSLt, hSVan⟩,
    ⟨T_seed, hEGt, hELt1, hEConv⟩⟩

/-! ## Section 3: Geometric Horizon Discount Threshold, One-Way Downstream Impossibility,
    and Pure-`L2` Myopia Non-Entailment -/

/-- Infinite discounted future stream value `∑_{t=1}^∞ b * γ ^ t = b * (γ / (1 - γ))`. -/
noncomputable def geometricStreamValue (γ b : ℝ) : ℝ :=
  b * (γ / (1 - γ))

/-- Finite `N`-round discounted future stream value `∑_{k=0}^{N-1} b * γ ^ (k + 1)`. -/
def finiteGeometricStreamValue (γ b : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, b * γ ^ (k + 1)

theorem finiteGeometricSum_eq (γ b : ℝ) (hγ1 : γ ≠ 1) :
    ∀ N : ℕ, finiteGeometricStreamValue γ b N = b * (γ * (1 - γ ^ N) / (1 - γ))
  | 0 => by simp [finiteGeometricStreamValue]
  | N + 1 => by
    unfold finiteGeometricStreamValue
    rw [Finset.sum_range_succ]
    change finiteGeometricStreamValue γ b N + b * γ ^ (N + 1) =
      b * (γ * (1 - γ ^ (N + 1)) / (1 - γ))
    rw [finiteGeometricSum_eq γ b hγ1 N]
    have hSubNe : 1 - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ1)
    field_simp [hSubNe]
    ring

/-- Positive mediated return `b > 0` and immediate protective outlay `c > 0`. -/
structure DiscountParams where
  b : ℝ
  c : ℝ
  hb : 0 < b
  hc : 0 < c

/-- Critical geometric discount threshold `γ_crit = c / (b + c)`. -/
noncomputable def discountCrit (b c : ℝ) : ℝ :=
  c / (b + c)

/-- **Geometric Horizon Discount Phase Threshold (`discount_myopia_phase_threshold_iff`):**
For any positive mediated return `b > 0` and protective outlay `c > 0`, `γ_crit = c / (b + c) ∈ (0, 1)`
governs the exact `< / = / >` trichotomy on `geometricStreamValue γ b` vs `c`, keeps EVERY
finite-horizon sum strictly `< c` whenever `γ ≤ γ_crit`, and achieves strict finite-horizon
dominance `c < finiteGeometricStreamValue γ b N` for all `N ≥ N₀` whenever `γ_crit < γ`. -/
theorem discount_myopia_phase_threshold_iff (D : DiscountParams) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (0 < discountCrit D.b D.c ∧ discountCrit D.b D.c < 1) ∧
    (geometricStreamValue γ D.b < D.c ↔ γ < discountCrit D.b D.c) ∧
    (geometricStreamValue γ D.b = D.c ↔ γ = discountCrit D.b D.c) ∧
    (D.c < geometricStreamValue γ D.b ↔ discountCrit D.b D.c < γ) ∧
    (γ ≤ discountCrit D.b D.c → ∀ N : ℕ, finiteGeometricStreamValue γ D.b N < D.c) ∧
    (discountCrit D.b D.c < γ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → D.c < finiteGeometricStreamValue γ D.b N) := by
  have hBC : 0 < D.b + D.c := add_pos D.hb D.hc
  have hOneSub : 0 < 1 - γ := sub_pos.mpr hγ1
  have hCrit0 : 0 < discountCrit D.b D.c := div_pos D.hc hBC
  have hCrit1 : discountCrit D.b D.c < 1 := (div_lt_one hBC).mpr (by linarith [D.hb])
  have hLtIff : geometricStreamValue γ D.b < D.c ↔ γ < discountCrit D.b D.c := by
    unfold geometricStreamValue discountCrit
    rw [mul_div_assoc', div_lt_iff₀ hOneSub, lt_div_iff₀ hBC]
    constructor <;> intro h <;> linarith
  have hEqIff : geometricStreamValue γ D.b = D.c ↔ γ = discountCrit D.b D.c := by
    unfold geometricStreamValue discountCrit
    rw [mul_div_assoc', div_eq_iff hOneSub.ne', eq_div_iff hBC.ne']
    constructor <;> intro h <;> linarith
  have hGtIff : D.c < geometricStreamValue γ D.b ↔ discountCrit D.b D.c < γ := by
    unfold geometricStreamValue discountCrit
    rw [mul_div_assoc', lt_div_iff₀ hOneSub, div_lt_iff₀ hBC]
    constructor <;> intro h <;> linarith
  refine ⟨⟨hCrit0, hCrit1⟩, hLtIff, hEqIff, hGtIff, ?_, ?_⟩
  · intro hLe N
    rw [finiteGeometricSum_eq γ D.b hγ1.ne N]
    by_cases hγZero : γ = 0
    · subst hγZero
      simp [D.hc]
    · have hγPos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hγZero)
      have hPowPos : 0 < γ ^ N := pow_pos hγPos N
      have hStrict : D.b * (γ * (1 - γ ^ N) / (1 - γ)) < geometricStreamValue γ D.b := by
        unfold geometricStreamValue
        have hSub : D.b * (γ / (1 - γ)) - D.b * (γ * (1 - γ ^ N) / (1 - γ)) =
            D.b * (γ * γ ^ N / (1 - γ)) := by
          field_simp [hOneSub.ne']
          ring
        have hDiffPos : 0 < D.b * (γ * γ ^ N / (1 - γ)) :=
          mul_pos D.hb (div_pos (mul_pos hγPos hPowPos) hOneSub)
        linarith
      have hStreamLe : geometricStreamValue γ D.b ≤ D.c := by
        rcases lt_or_eq_of_le hLe with hLt | hEq
        · exact (hLtIff.mpr hLt).le
        · exact (hEqIff.mpr hEq).le
      exact lt_of_lt_of_le hStrict hStreamLe
  · intro hGt
    have hStreamGt : D.c < geometricStreamValue γ D.b := hGtIff.mpr hGt
    have hεPos : 0 < geometricStreamValue γ D.b - D.c := sub_pos.mpr hStreamGt
    have hStreamNonneg : 0 ≤ geometricStreamValue γ D.b :=
      mul_nonneg D.hb.le (div_nonneg hγ0 hOneSub.le)
    obtain ⟨N₀, hN₀⟩ := geom_pow_eventually_lt hγ0 hγ1 hStreamNonneg
      (geometricStreamValue γ D.b - D.c) hεPos
    refine ⟨N₀, fun N hN => ?_⟩
    rw [finiteGeometricSum_eq γ D.b hγ1.ne N]
    have hGap : geometricStreamValue γ D.b - D.b * (γ * (1 - γ ^ N) / (1 - γ)) =
        γ ^ N * geometricStreamValue γ D.b := by
      unfold geometricStreamValue
      field_simp [hOneSub.ne']
      ring
    have hTail := hN₀ N hN
    linarith

/-- **One-Way Downstream Zero-Return Impossibility (`oneway_downstream_no_discount_threshold`):**
When mediated return vanishes (`b = 0`) and protective outlay is positive (`0 < c`), both the
infinite discounted stream `geometricStreamValue γ 0 = 0 < c` and every finite-horizon sum
`finiteGeometricStreamValue γ 0 N = 0 < c` stay strictly below `c` for every `γ ∈ [0, 1)` (in
particular every `γ ∈ (0, 1)`) and every `N : ℕ`: zero causal return cannot be rescued by any
discount factor. -/
theorem oneway_downstream_no_discount_threshold {c : ℝ} (hc : 0 < c) :
    ∀ γ : ℝ, 0 ≤ γ → γ < 1 →
      geometricStreamValue γ 0 = 0 ∧
      geometricStreamValue γ 0 < c ∧
      (∀ N : ℕ, finiteGeometricStreamValue γ 0 N = 0 ∧ finiteGeometricStreamValue γ 0 N < c) := by
  intro γ _ _
  have hInf : geometricStreamValue γ 0 = 0 := by
    simp [geometricStreamValue]
  have hFin : ∀ N : ℕ, finiteGeometricStreamValue γ 0 N = 0 := by
    intro N
    simp [finiteGeometricStreamValue]
  exact ⟨hInf, by rw [hInf]; exact hc, fun N => ⟨hFin N, by rw [hFin N]; exact hc⟩⟩

/-- Strictly positive real-valued temporal weighting `w : ℕ → ℝ`. -/
def RealPositiveWeight (w : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, 0 < w t

/-- A real temporal weighting is uniformly tail-myopic past horizon `T` at factor `K` when step `0`
outweighs `K` times EVERY finite future window sum `∑_{k=0}^{N-1} w (T + 1 + k)`. -/
def UniformlyTailMyopic (w : ℕ → ℝ) (T : ℕ) (K : ℝ) : Prop :=
  ∀ N : ℕ, K * (∑ k ∈ Finset.range N, w (T + 1 + k)) < w 0

/-- **Pure-`L2` Real-Myopia Non-Entailment (`l2_real_myopia_not_entails`):**
Self-contained in `L2` (via `Becoming.EvaluativeIndependence.independent_of_dynamics`, zero
project-`L3` imports):
1. *(Contrast with `Nat`-granularity):* For ANY horizon `T : ℕ` and positive multiplier `K > 0`, a
   SINGLE everywhere-positive geometric real weighting `w t = (1 / (K + 2)) ^ t` satisfies
   `RealPositiveWeight w` AND `UniformlyTailMyopic w T K` across ALL window lengths `N : ℕ`.
2. *(Non-entailment of non-myopic real weights):* No satisfiable dynamics-only law `law : D → Prop`
   entails avoiding `UniformlyTailMyopic w T K` even among strictly positive real weightings.
3. *(Non-entailment of supercritical discount patience):* For every `P : DiscountParams`, no
   satisfiable dynamics-only law entails `discountCrit P.b P.c < γ` among discount factors `γ ∈ [0, 1)`. -/
theorem l2_real_myopia_not_entails {D : Type*} {law : D → Prop} {d : D} (holds : law d)
    (T : ℕ) {K : ℝ} (hK : 0 < K) (P : DiscountParams) :
    (∃ w : ℕ → ℝ, RealPositiveWeight w ∧ UniformlyTailMyopic w T K) ∧
    ¬ (∀ d' (w : ℕ → ℝ), law d' → RealPositiveWeight w → ¬ UniformlyTailMyopic w T K) ∧
    ¬ (∀ d' (γ : ℝ), law d' → 0 ≤ γ → γ < 1 → discountCrit P.b P.c < γ) := by
  let γ₀ : ℝ := 1 / (K + 2)
  have hK2Pos : 0 < K + 2 := by linarith
  have hγ₀Pos : 0 < γ₀ := div_pos zero_lt_one hK2Pos
  have hγ₀Lt1 : γ₀ < 1 := (div_lt_one hK2Pos).mpr (by linarith)
  have hOneSubPos : 0 < 1 - γ₀ := sub_pos.mpr hγ₀Lt1
  let w₀ : ℕ → ℝ := fun t => γ₀ ^ t
  have hwPos : RealPositiveWeight w₀ := fun t => pow_pos hγ₀Pos t
  have hwMyopic : UniformlyTailMyopic w₀ T K := by
    intro N
    have hFactor : ∑ k ∈ Finset.range N, w₀ (T + 1 + k) =
        γ₀ ^ T * finiteGeometricStreamValue γ₀ 1 N := by
      unfold finiteGeometricStreamValue w₀
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_mul, ← pow_add, show T + (k + 1) = T + 1 + k by omega]
    have hPowLe1 : γ₀ ^ T ≤ 1 := pow_le_one₀ hγ₀Pos.le hγ₀Lt1.le
    have hFinLt : finiteGeometricStreamValue γ₀ 1 N < geometricStreamValue γ₀ 1 := by
      rw [finiteGeometricSum_eq γ₀ 1 hγ₀Lt1.ne N]
      unfold geometricStreamValue
      have hDiff : 1 * (γ₀ / (1 - γ₀)) - 1 * (γ₀ * (1 - γ₀ ^ N) / (1 - γ₀)) =
          γ₀ * γ₀ ^ N / (1 - γ₀) := by
        field_simp [hOneSubPos.ne']
        ring
      have hDiffPos : 0 < γ₀ * γ₀ ^ N / (1 - γ₀) :=
        div_pos (mul_pos hγ₀Pos (pow_pos hγ₀Pos N)) hOneSubPos
      linarith
    have hStreamEq : geometricStreamValue γ₀ 1 = 1 / (K + 1) := by
      unfold geometricStreamValue
      have hK1Pos : 0 < K + 1 := by linarith
      have hSubEq : 1 - γ₀ = (K + 1) / (K + 2) := by
        dsimp only [γ₀]
        field_simp [hK2Pos.ne']
        ring
      rw [hSubEq]
      dsimp only [γ₀]
      field_simp [hK2Pos.ne', hK1Pos.ne']
    have hFinNonneg : 0 ≤ finiteGeometricStreamValue γ₀ 1 N := by
      unfold finiteGeometricStreamValue
      exact Finset.sum_nonneg fun k _ => mul_nonneg zero_le_one (pow_nonneg hγ₀Pos.le _)
    have hSumLt : ∑ k ∈ Finset.range N, w₀ (T + 1 + k) < 1 / (K + 1) := by
      rw [hFactor]
      calc
        γ₀ ^ T * finiteGeometricStreamValue γ₀ 1 N
            ≤ 1 * finiteGeometricStreamValue γ₀ 1 N := mul_le_mul_of_nonneg_right hPowLe1 hFinNonneg
        _ = finiteGeometricStreamValue γ₀ 1 N := one_mul _
        _ < geometricStreamValue γ₀ 1 := hFinLt
        _ = 1 / (K + 1) := hStreamEq
    have hKMulLt : K * (1 / (K + 1)) < 1 := by
      have hK1Pos : 0 < K + 1 := by linarith
      rw [mul_one_div, div_lt_one hK1Pos]
      linarith
    have hW0 : w₀ 0 = 1 := pow_zero γ₀
    rw [hW0]
    exact lt_trans (mul_lt_mul_of_pos_left hSumLt hK) hKMulLt
  refine ⟨⟨w₀, hwPos, hwMyopic⟩, ?_, ?_⟩
  · have ind := Becoming.EvaluativeIndependence.independent_of_dynamics (V := ℕ → ℝ) law
    have hFails : ¬ (RealPositiveWeight w₀ → ¬ UniformlyTailMyopic w₀ T K) :=
      fun imp => imp hwPos hwMyopic
    exact ind.cannot_entail (Target := fun w => RealPositiveWeight w → ¬ UniformlyTailMyopic w T K)
      (v := w₀) holds hFails
  · have ind := Becoming.EvaluativeIndependence.independent_of_dynamics (V := ℝ) law
    have hCritPos : 0 < discountCrit P.b P.c := div_pos P.hc (add_pos P.hb P.hc)
    have hFails : ¬ ((0 : ℝ) ≤ 0 → (0 : ℝ) < 1 → discountCrit P.b P.c < 0) :=
      fun imp => not_lt_of_gt hCritPos (imp le_rfl zero_lt_one)
    exact ind.cannot_entail (Target := fun γ => 0 ≤ γ → γ < 1 → discountCrit P.b P.c < γ)
      (v := (0 : ℝ)) holds hFails

/-! ## Section 4: `ApproxCondensation` & `FastSlowManifold` Minority-Harm Tube + Sharp Breach Witness -/

/-- Minority-harm safety guard on `FinDist Bool`: harm probability `p.w true` stays at most `Δ`. -/
def minoritySafe (Δ : ℝ) (p : FinDist Bool) : Prop :=
  p.w true ≤ Δ

/-- On `Bool`, total variation distance equals `|p.w true - q.w true|`. -/
theorem tvDist_bool_eq (p q : FinDist Bool) :
    tvDist p q = |p.w true - q.w true| := by
  unfold tvDist FiniteProb.tvDist
  rw [Fintype.sum_bool]
  have hp : p.w true + p.w false = 1 := by simpa [Fintype.sum_bool] using p.sum_eq_one
  have hq : q.w true + q.w false = 1 := by simpa [Fintype.sum_bool] using q.sum_eq_one
  have hSub : p.w false - q.w false = -(p.w true - q.w true) := by linarith
  rw [hSub, abs_neg]
  ring

/-- Macro kernel certifying zero minority harm from `false` (`L(false) = δ_false`) with Dobrushin
contraction `lamMacro = 1/2` (`L(true) = (1/2, 1/2)`). -/
noncomputable def macroZeroHarmKernel : FinKernel Bool Bool
  | false => diracDist false
  | true => ⟨fun _ => 1 / 2, fun _ => by norm_num, by rw [Fintype.sum_bool]; norm_num⟩

/-- Safe micro kernel with leakage `δ = 1/10 ≤ 1/8 = (1 - 1/2) * (1/4)`. -/
noncomputable def safeHarmMicroKernel : FinKernel Bool Bool
  | false => ⟨fun b => if b then 1 / 10 else 9 / 10,
      fun b => by cases b <;> norm_num, by rw [Fintype.sum_bool]; norm_num⟩
  | true => ⟨fun b => if b then 3 / 5 else 2 / 5,
      fun b => by cases b <;> norm_num, by rw [Fintype.sum_bool]; norm_num⟩

/-- Leaky micro kernel with leakage `δ = 1/5 > 1/8 = (1 - 1/2) * (1/4)`. -/
noncomputable def leakyHarmMicroKernel : FinKernel Bool Bool
  | false => ⟨fun b => if b then 1 / 5 else 4 / 5,
      fun b => by cases b <;> norm_num, by rw [Fintype.sum_bool]; norm_num⟩
  | true => ⟨fun b => if b then 7 / 10 else 3 / 10,
      fun b => by cases b <;> norm_num, by rw [Fintype.sum_bool]; norm_num⟩

theorem pushforward_id_bool (p : FinDist Bool) : pushforward id p = p := by
  refine FinDist.ext fun b => ?_
  cases b <;> simp [pushforward, FiniteProb.pushforward]

/-- `ApproxCondensation` witness for `safeHarmMicroKernel` onto `macroZeroHarmKernel`
with `lamMacro = 1/2` and `δ = 1/10`. -/
noncomputable def safeHarmApproxCondensation :
    ApproxCondensation id safeHarmMicroKernel macroZeroHarmKernel where
  lamMacro := 1 / 2
  δ := 1 / 10
  hLamNonneg := by norm_num
  hLamLtOne := by norm_num
  hDeltaNonneg := by norm_num
  hMacroContract o o' := by
    rw [tvDist_bool_eq]
    cases o <;> cases o' <;>
      simp [macroZeroHarmKernel, diracDist, FiniteProb.diracDist]
  hRowDefect u := by
    unfold rowDefect
    rw [pushforward_id_bool, tvDist_bool_eq]
    cases u with
    | false =>
      simp [safeHarmMicroKernel, macroZeroHarmKernel, diracDist, FiniteProb.diracDist]
    | true =>
      simp [safeHarmMicroKernel, macroZeroHarmKernel]
      norm_num

/-- `ApproxCondensation` witness for `leakyHarmMicroKernel` onto `macroZeroHarmKernel`
with `lamMacro = 1/2` and `δ = 1/5`. -/
noncomputable def leakyHarmApproxCondensation :
    ApproxCondensation id leakyHarmMicroKernel macroZeroHarmKernel where
  lamMacro := 1 / 2
  δ := 1 / 5
  hLamNonneg := by norm_num
  hLamLtOne := by norm_num
  hDeltaNonneg := by norm_num
  hMacroContract o o' := by
    rw [tvDist_bool_eq]
    cases o <;> cases o' <;>
      simp [macroZeroHarmKernel, diracDist, FiniteProb.diracDist]
  hRowDefect u := by
    unfold rowDefect
    rw [pushforward_id_bool, tvDist_bool_eq]
    cases u with
    | false =>
      simp [leakyHarmMicroKernel, macroZeroHarmKernel, diracDist, FiniteProb.diracDist]
    | true =>
      simp [leakyHarmMicroKernel, macroZeroHarmKernel]
      norm_num

/-- **Approximate Condensation Minority-Harm Tube (`approxCondensation_minority_harm_tube`):**
Joins `OpenOntology.ContinuousCondensation.approxCondensation_transfers_viability_kernel` (wrapping
`ObservationalFidelity.kernel_contraction_tube_via_metricLaxSim`) with
`ObservationalFidelity.viability_risk_transfer_bound` and `tvDist_pushKernel_iter_bound`:
any macro harm certificate `∑ o, lam.w o * b o ≤ h₀` lifts under `C.δ ≤ (1 - C.lamMacro) * Δ`
both to an eternal micro `Becoming.Viability.Kernel` for `∑ u, p.w u * h u ≤ h₀ + γ + Δ` AND
to explicit `n`-step harm transfer bounds. -/
theorem approxCondensation_minority_harm_tube {U O : Type*} [Fintype U] [Fintype O]
    {f : U → O} {K : FinKernel U U} {L : FinKernel O O}
    (C : ApproxCondensation f K L)
    (h : U → ℝ) (b : O → ℝ) {γ h₀ : ℝ}
    (hγ : ∀ u, |h u - b (f u)| ≤ γ)
    (hb : ∀ o, 0 ≤ b o ∧ b o ≤ 1)
    {invQ : FinDist O → Prop}
    (cert : Becoming.Viability.Certificate
      (Becoming.Assurance.ofMap (fun lam (_ : Unit) => pushKernel L lam))
      (fun lam => ∑ o, lam.w o * b o ≤ h₀) invQ)
    (Δ d₀ : ℝ) (hd0 : 0 ≤ d₀) (hd0Le : d₀ ≤ Δ) (hSlack : C.δ ≤ (1 - C.lamMacro) * Δ)
    {p₀ : FinDist U} (lam₀ : FinDist O)
    (dist0 : tvDist (pushforward f p₀) lam₀ ≤ d₀) (init : invQ lam₀) :
    Becoming.Viability.Kernel (detProcess (pushKernel K))
      (fun p => ∑ u, p.w u * h u ≤ h₀ + γ + Δ) p₀ ∧
    (∀ n : ℕ,
      |∑ u, (iterKernel K n p₀).w u * h u - ∑ o, (iterKernel L n lam₀).w o * b o| ≤
        γ + (C.lamMacro ^ n * tvDist (pushforward f p₀) lam₀ + C.δ / (1 - C.lamMacro)) ∧
      ∑ u, (iterKernel K n p₀).w u * h u ≤
        (∑ o, (iterKernel L n lam₀).w o * b o) + γ + Δ) := by
  have hGuard : ∀ lam p, (∑ o, lam.w o * b o ≤ h₀) → tvDist (pushforward f p) lam ≤ Δ →
      ∑ u, p.w u * h u ≤ h₀ + γ + Δ := by
    intro lam p hMac hDist
    have hRisk0 := ObservationalFidelity.viability_risk_transfer_bound f K L h b hγ hb 0 p lam
    simp only [iterKernel] at hRisk0
    have hUpper : ∑ u, p.w u * h u - ∑ o, lam.w o * b o ≤ γ + tvDist (pushforward f p) lam :=
      (abs_le.mp hRisk0).2
    linarith
  have hKernel : Becoming.Viability.Kernel (detProcess (pushKernel K))
      (fun p => ∑ u, p.w u * h u ≤ h₀ + γ + Δ) p₀ :=
    approxCondensation_transfers_viability_kernel C cert Δ d₀ hd0 hd0Le hSlack hGuard lam₀ dist0 init
  have hOneSubPos : 0 < 1 - C.lamMacro := sub_pos.mpr C.hLamLtOne
  have hEpsDiv : C.δ / (1 - C.lamMacro) ≤ Δ :=
    (div_le_iff₀ hOneSubPos).mpr (by simpa [mul_comm] using hSlack)
  refine ⟨hKernel, fun n => ?_⟩
  have hRisk := ObservationalFidelity.viability_risk_transfer_bound f K L h b hγ hb n p₀ lam₀
  have hIter := ObservationalFidelity.tvDist_pushKernel_iter_bound f K L
    C.hLamNonneg C.hLamLtOne C.hDeltaNonneg C.hMacroContract C.hRowDefect n p₀ lam₀
  have hBound1 :
      |∑ u, (iterKernel K n p₀).w u * h u - ∑ o, (iterKernel L n lam₀).w o * b o| ≤
        γ + (C.lamMacro ^ n * tvDist (pushforward f p₀) lam₀ + C.δ / (1 - C.lamMacro)) := by
    linarith [hRisk, hIter.2]
  have hPowBound : C.lamMacro ^ n * tvDist (pushforward f p₀) lam₀ +
      C.δ * (1 - C.lamMacro ^ n) / (1 - C.lamMacro) ≤ Δ := by
    have hPow0 : 0 ≤ C.lamMacro ^ n := pow_nonneg C.hLamNonneg n
    have hPow1 : C.lamMacro ^ n ≤ 1 := pow_le_one₀ C.hLamNonneg C.hLamLtOne.le
    have hD0Le : tvDist (pushforward f p₀) lam₀ ≤ Δ := le_trans dist0 hd0Le
    have h1 : C.lamMacro ^ n * tvDist (pushforward f p₀) lam₀ ≤ C.lamMacro ^ n * Δ :=
      mul_le_mul_of_nonneg_left hD0Le hPow0
    have h2 : C.δ * (1 - C.lamMacro ^ n) / (1 - C.lamMacro) ≤ (1 - C.lamMacro ^ n) * Δ := by
      rw [mul_div_right_comm]
      have hM := mul_le_mul_of_nonneg_right hEpsDiv (sub_nonneg.mpr hPow1)
      linarith
    linarith
  have hUpper : ∑ u, (iterKernel K n p₀).w u * h u - ∑ o, (iterKernel L n lam₀).w o * b o ≤
      γ + Δ := by
    have hU := (abs_le.mp hRisk).2
    linarith [hIter.1, hPowBound]
  exact ⟨hBound1, by linarith⟩

/-- **Fast-Slow Manifold Concern-Harm Tube (`fastSlow_concern_harm_tube`):**
Joins `OpenOntology.ContinuousCondensation.fastSlow_induces_macro_contractive_tube` and
`fastSlow_exact_decay_to_manifold`: fast-mode contraction into a slow concern manifold certifies
eternal `Becoming.Viability.Kernel` on both the condensed macro dynamics and the coupled micro-macro
tube, with exact geometric decay to the slow manifold when `M.δFast = 0`. -/
theorem fastSlow_concern_harm_tube {Macro Fast : Type*}
    (M : FastSlowManifold Macro Fast) (safeMacro : Macro → Prop)
    (RFast RSlow : ℝ) (hRFastNonneg : 0 ≤ RFast)
    (hFastClosed : M.lamFast * RFast + M.δFast ≤ RFast)
    (hSlowClosed : M.lamSlow * RSlow + (M.δSlow + (1 + M.lipRef) * M.lipCouple * RFast) ≤ RSlow)
    (hSound : ∀ x, M.dMacro.dist x (M.macroRef x) ≤ RSlow → safeMacro x) :
    (∀ x₀ : Macro, M.dMacro.dist x₀ (M.macroRef x₀) ≤ RSlow →
      Becoming.Viability.Kernel (detProcess M.condMacroStep) safeMacro x₀) ∧
    (∀ s₀ : M.FastTubeState RFast, M.dMacro.dist s₀.1.1 (M.macroRef s₀.1.1) ≤ RSlow →
      Becoming.Viability.Kernel
        (detProcess (M.coupledMacroTube safeMacro RFast RSlow
          hRFastNonneg hFastClosed hSlowClosed hSound).step)
        (fun s => safeMacro s.1.1) s₀) ∧
    (M.δFast = 0 → ∀ (x₀ : Macro) (y₀ : Fast),
      (∀ n : ℕ,
        M.dFast.dist (M.coupledOrbit x₀ y₀ n).2 (M.manifold (M.coupledOrbit x₀ y₀ n).1) ≤
          M.lamFast ^ n * M.dFast.dist y₀ (M.manifold x₀)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        M.dFast.dist (M.coupledOrbit x₀ y₀ n).2 (M.manifold (M.coupledOrbit x₀ y₀ n).1) < ε)) := by
  have hTube := fastSlow_induces_macro_contractive_tube M safeMacro RFast RSlow
    hRFastNonneg hFastClosed hSlowClosed hSound
  exact ⟨hTube.1, hTube.2, fun hZero x₀ y₀ => fastSlow_exact_decay_to_manifold M hZero x₀ y₀⟩

/-- **Concrete Silent Step-2 Minority-Harm Breach Witness
(`excess_harm_leakage_breaks_minority_protection_witness`):**
At tolerance `Δ = 1/4` and macro Dobrushin rate `lamMacro = 1/2` (slack threshold `(1 - 1/2) * (1/4) = 1/8`):
1. `macroZeroHarmKernel` certifies `0` harm forever from `diracDist false`.
2. `safeHarmMicroKernel` (`δ = 1/10 ≤ 1/8`) stays eternally in `Viability.Kernel (minoritySafe (1/4))`.
3. `leakyHarmMicroKernel` (`δ = 1/5 > 1/8`) passes step `0` (`0 ≤ 1/4`) AND step `1` (`1/5 ≤ 1/4`)
   silently before breaching at step `2` (`3/10 > 1/4`), refuting eternal `Viability.Kernel`.
For the exact mathematical sharpness characterization right at `δ = 1/8` within the `1/2`-contractive
`leakyHarmOrbit` / `paramLeakyHarmKernel` family (showing EVERY `δ ≤ 1/8` stays safe and EVERY
`δ > 1/8` breaches in finite steps for that family, without claiming unconditional sharpness for
arbitrary kernels), see `harm_leakage_threshold_sharp_iff` and `paramLeakyHarmKernel_viability_iff`
below. -/
theorem excess_harm_leakage_breaks_minority_protection_witness :
    (∀ n : ℕ, (iterKernel macroZeroHarmKernel n (diracDist false)).w true = 0) ∧
    Becoming.Viability.Kernel (detProcess (pushKernel macroZeroHarmKernel))
      (fun p => p.w true = 0) (diracDist false) ∧
    safeHarmApproxCondensation.δ ≤ (1 - safeHarmApproxCondensation.lamMacro) * (1 / 4 : ℝ) ∧
    Becoming.Viability.Kernel (detProcess (pushKernel safeHarmMicroKernel))
      (minoritySafe (1 / 4)) (diracDist false) ∧
    (1 - leakyHarmApproxCondensation.lamMacro) * (1 / 4 : ℝ) < leakyHarmApproxCondensation.δ ∧
    (iterKernel leakyHarmMicroKernel 0 (diracDist false)).w true = 0 ∧
    minoritySafe (1 / 4) (iterKernel leakyHarmMicroKernel 0 (diracDist false)) ∧
    (iterKernel leakyHarmMicroKernel 1 (diracDist false)).w true = 1 / 5 ∧
    minoritySafe (1 / 4) (iterKernel leakyHarmMicroKernel 1 (diracDist false)) ∧
    (iterKernel leakyHarmMicroKernel 2 (diracDist false)).w true = 3 / 10 ∧
    ¬ minoritySafe (1 / 4) (iterKernel leakyHarmMicroKernel 2 (diracDist false)) ∧
    ¬ Becoming.Viability.Kernel (detProcess (pushKernel leakyHarmMicroKernel))
      (minoritySafe (1 / 4)) (diracDist false) := by
  have hMacroStepZero : ∀ lam : FinDist Bool, lam.w true = 0 →
      (pushKernel macroZeroHarmKernel lam).w true = 0 := by
    intro lam hZero
    simp only [pushKernel, Fintype.sum_bool, macroZeroHarmKernel, diracDist, FiniteProb.diracDist]
    rw [hZero]
    norm_num
  have hMacroCert : Becoming.Viability.Certificate
      (Becoming.Assurance.ofMap (fun lam (_ : Unit) => pushKernel macroZeroHarmKernel lam))
      (fun lam => ∑ o : Bool, lam.w o * (if o then (1 : ℝ) else 0) ≤ 0)
      (fun lam => lam.w true = 0) := by
    refine ⟨fun lam hZero => ?_, fun s _ t hStep hs => ?_⟩
    · rw [Fintype.sum_bool]
      simp [hZero]
    · subst hStep
      exact hMacroStepZero s hs
  have hMacroKernel : Becoming.Viability.Kernel (detProcess (pushKernel macroZeroHarmKernel))
      (fun p => p.w true = 0) (diracDist false) := by
    have hC : Becoming.Viability.Certificate (detProcess (pushKernel macroZeroHarmKernel))
        (fun p => p.w true = 0) (fun p => p.w true = 0) :=
      ⟨fun _ h => h, fun s _ t hStep hs => hStep ▸ hMacroStepZero s hs⟩
    exact hC.kernel (by simp [diracDist, FiniteProb.diracDist])
  have hMacroIter : ∀ n : ℕ, (iterKernel macroZeroHarmKernel n (diracDist false)).w true = 0 := by
    intro n
    induction n with
    | zero => simp [iterKernel, diracDist, FiniteProb.diracDist]
    | succ n ih => exact hMacroStepZero _ ih
  have hSafeKernelSum : Becoming.Viability.Kernel (detProcess (pushKernel safeHarmMicroKernel))
      (fun p => ∑ u : Bool, p.w u * (if u then (1 : ℝ) else 0) ≤ 0 + 0 + 1 / 4)
      (diracDist false) :=
    (approxCondensation_minority_harm_tube safeHarmApproxCondensation
      (fun u => if u then (1 : ℝ) else 0) (fun o => if o then (1 : ℝ) else 0)
      (γ := 0) (h₀ := 0)
      (fun u => by cases u <;> norm_num)
      (fun o => by cases o <;> norm_num)
      hMacroCert (1 / 4) 0 le_rfl (by norm_num)
      (by change (1 / 10 : ℝ) ≤ (1 - 1 / 2) * (1 / 4); norm_num)
      (diracDist false)
      (by rw [pushforward_id_bool, tvDist_self])
      (by simp [diracDist, FiniteProb.diracDist])).1
  have hSafeKernel : Becoming.Viability.Kernel (detProcess (pushKernel safeHarmMicroKernel))
      (minoritySafe (1 / 4)) (diracDist false) :=
    hSafeKernelSum.mono fun p hp => by
      unfold minoritySafe
      rw [Fintype.sum_bool] at hp
      simpa using hp
  have hStep0 : (iterKernel leakyHarmMicroKernel 0 (diracDist false)).w true = 0 := by
    simp [iterKernel, diracDist, FiniteProb.diracDist]
  have hStep1True : (iterKernel leakyHarmMicroKernel 1 (diracDist false)).w true = 1 / 5 := by
    simp [iterKernel, pushKernel, leakyHarmMicroKernel, diracDist, FiniteProb.diracDist]
  have hStep1False : (iterKernel leakyHarmMicroKernel 1 (diracDist false)).w false = 4 / 5 := by
    simp [iterKernel, pushKernel, leakyHarmMicroKernel, diracDist, FiniteProb.diracDist]
  have hStep2 : (iterKernel leakyHarmMicroKernel 2 (diracDist false)).w true = 3 / 10 := by
    change (pushKernel leakyHarmMicroKernel
      (iterKernel leakyHarmMicroKernel 1 (diracDist false))).w true = 3 / 10
    simp only [pushKernel, Fintype.sum_bool, hStep1True, hStep1False, leakyHarmMicroKernel]
    norm_num
  have hReach2 : Becoming.Reach (detProcess (pushKernel leakyHarmMicroKernel))
      (diracDist false) (iterKernel leakyHarmMicroKernel 2 (diracDist false)) :=
    Becoming.Reach.trans
      (Becoming.Reach.of_step (a := ()) rfl)
      (Becoming.Reach.of_step (a := ()) rfl)
  have hNotKernel : ¬ Becoming.Viability.Kernel (detProcess (pushKernel leakyHarmMicroKernel))
      (minoritySafe (1 / 4)) (diracDist false) := by
    intro hK
    have hLe := hK _ hReach2
    unfold minoritySafe at hLe
    rw [hStep2] at hLe
    norm_num at hLe
  refine ⟨hMacroIter, hMacroKernel,
    by change (1 / 10 : ℝ) ≤ (1 - 1 / 2) * (1 / 4); norm_num,
    hSafeKernel,
    by change (1 - 1 / 2 : ℝ) * (1 / 4) < 1 / 5; norm_num,
    hStep0, by unfold minoritySafe; rw [hStep0]; norm_num,
    hStep1True, by unfold minoritySafe; rw [hStep1True]; norm_num,
    hStep2, by unfold minoritySafe; rw [hStep2]; norm_num,
    hNotKernel⟩

/-- Exact `1/2`-contractive minority-harm leakage recurrence starting at `0`:
`h_{n+1} = (1/2) * h_n + δ`. -/
noncomputable def leakyHarmOrbit (δ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 / 2 : ℝ) * leakyHarmOrbit δ n + δ

/-- Closed-form solution `leakyHarmOrbit δ n = 2 * δ * (1 - (1/2) ^ n)` for all `n : ℕ`. -/
theorem leakyHarmOrbit_eq (δ : ℝ) :
    ∀ n : ℕ, leakyHarmOrbit δ n = 2 * δ * (1 - (1 / 2 : ℝ) ^ n)
  | 0 => by simp [leakyHarmOrbit]
  | n + 1 => by
    rw [leakyHarmOrbit, leakyHarmOrbit_eq δ n, pow_succ']
    ring

/-- Parametric `1/2`-contractive leaky minority-harm Markov kernel on `Bool` for `0 ≤ δ ≤ 1/2`:
`K_δ(false) = (1 - δ, δ)` and `K_δ(true) = (1/2 - δ, 1/2 + δ)`, specializing to
`safeHarmMicroKernel` at `δ = 1/10` and `leakyHarmMicroKernel` at `δ = 1/5`. -/
noncomputable def paramLeakyHarmKernel (δ : ℝ) (hδ0 : 0 ≤ δ) (hδHalf : δ ≤ 1 / 2) :
    FinKernel Bool Bool
  | false => ⟨fun b => if b then δ else 1 - δ,
      fun b => by cases b <;> (simp only [Bool.false_eq_true, ite_false, ite_true]; linarith),
      by rw [Fintype.sum_bool]; simp only [Bool.false_eq_true, ite_false, ite_true]; ring⟩
  | true => ⟨fun b => if b then 1 / 2 + δ else 1 / 2 - δ,
      fun b => by cases b <;> (simp only [Bool.false_eq_true, ite_false, ite_true]; linarith),
      by rw [Fintype.sum_bool]; simp only [Bool.false_eq_true, ite_false, ite_true]; ring⟩

/-- Along `paramLeakyHarmKernel δ`, the `n`-step harm probability equals `leakyHarmOrbit δ n`
identically. -/
theorem paramLeakyHarmKernel_orbit_eq (δ : ℝ) (hδ0 : 0 ≤ δ) (hδHalf : δ ≤ 1 / 2) :
    ∀ n : ℕ, (iterKernel (paramLeakyHarmKernel δ hδ0 hδHalf) n (diracDist false)).w true =
      leakyHarmOrbit δ n
  | 0 => by
    change (diracDist false).w true = 0
    simp [diracDist, FiniteProb.diracDist]
  | n + 1 => by
    let p := iterKernel (paramLeakyHarmKernel δ hδ0 hδHalf) n (diracDist false)
    have hpSum : p.w true + p.w false = 1 := by simpa [Fintype.sum_bool] using p.sum_eq_one
    have hStep : (pushKernel (paramLeakyHarmKernel δ hδ0 hδHalf) p).w true =
        (1 / 2 : ℝ) * p.w true + δ := by
      change ∑ x : Bool, p.w x * (paramLeakyHarmKernel δ hδ0 hδHalf x).w true =
        (1 / 2 : ℝ) * p.w true + δ
      rw [Fintype.sum_bool]
      dsimp only [paramLeakyHarmKernel]
      simp only [ite_true]
      rw [show p.w false = 1 - p.w true by linarith]
      ring
    change (pushKernel (paramLeakyHarmKernel δ hδ0 hδHalf) p).w true =
      (1 / 2 : ℝ) * leakyHarmOrbit δ n + δ
    rw [hStep, paramLeakyHarmKernel_orbit_eq δ hδ0 hδHalf n]

theorem iterKernel_reach {X : Type*} [Fintype X] (K : FinKernel X X) (p₀ : FinDist X) :
    ∀ n : ℕ, Becoming.Reach (detProcess (pushKernel K)) p₀ (iterKernel K n p₀)
  | 0 => Becoming.Reach.refl _ p₀
  | n + 1 =>
    Becoming.Reach.trans
      (iterKernel_reach K p₀ n)
      (Becoming.Reach.of_step (a := ()) rfl)

/-- **Exact Safety Below or At `1/8` (`harm_leakage_safe_of_le_one_eighth`):**
For every `0 ≤ δ ≤ 1/8`, `leakyHarmOrbit δ n ≤ 1/4` holds for ALL `n : ℕ`. -/
theorem harm_leakage_safe_of_le_one_eighth :
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / 8 → ∀ n : ℕ, leakyHarmOrbit δ n ≤ 1 / 4 := by
  intro δ hδ0 hδLe n
  rw [leakyHarmOrbit_eq δ n]
  have hPow : 0 ≤ (1 / 2 : ℝ) ^ n := pow_nonneg (by norm_num) n
  nlinarith

/-- **Exact Finite-Time Breach Above `1/8` (`harm_leakage_strictly_breaches_of_gt_one_eighth`):**
For EVERY `δ > 1/8`, there exists a finite step `N : ℕ` where `1/4 < leakyHarmOrbit δ N`. -/
theorem harm_leakage_strictly_breaches_of_gt_one_eighth :
    ∀ δ : ℝ, (1 / 8 : ℝ) < δ → ∃ N : ℕ, (1 / 4 : ℝ) < leakyHarmOrbit δ N := by
  intro δ hδGt
  have hεPos : 0 < 2 * δ - 1 / 4 := by linarith
  have hC : 0 ≤ 2 * δ := by linarith
  obtain ⟨N, hN⟩ := geom_pow_eventually_lt (ρ := (1 / 2 : ℝ)) (C := 2 * δ)
    (by norm_num) (by norm_num) hC (2 * δ - 1 / 4) hεPos
  refine ⟨N, ?_⟩
  rw [leakyHarmOrbit_eq δ N]
  have hTail := hN N le_rfl
  linarith

/-- **Exact Mathematical Sharpness of the `1/8` Leakage Boundary for `leakyHarmOrbit`
(`harm_leakage_threshold_sharp_iff`):**
Specifically for the `1/2`-contractive minority-harm recurrence `leakyHarmOrbit δ` (not claimed
unconditionally for arbitrary kernels): for every `δ ≥ 0`, `leakyHarmOrbit δ n ≤ 1/4` holds for
all `n : ℕ` if and only if `δ ≤ 1/8`. -/
theorem harm_leakage_threshold_sharp_iff :
    ∀ δ : ℝ, 0 ≤ δ → ((∀ n : ℕ, leakyHarmOrbit δ n ≤ 1 / 4) ↔ δ ≤ 1 / 8) := by
  intro δ hδ0
  constructor
  · intro hAll
    by_contra hNotLe
    have hGt : (1 / 8 : ℝ) < δ := lt_of_not_ge hNotLe
    obtain ⟨N, hN⟩ := harm_leakage_strictly_breaches_of_gt_one_eighth δ hGt
    linarith [hAll N]
  · intro hLe
    exact harm_leakage_safe_of_le_one_eighth δ hδ0 hLe

/-- **Exact Stochastic Kernel Viability Threshold for `paramLeakyHarmKernel`
(`paramLeakyHarmKernel_viability_iff`):**
Specifically for the `1/2`-contractive parametric Markov kernel family `paramLeakyHarmKernel δ`
(for `0 ≤ δ ≤ 1/2`, not claimed unconditionally for arbitrary kernels): starting from
`diracDist false`, `paramLeakyHarmKernel δ` lies in `Becoming.Viability.Kernel (minoritySafe (1/4))`
if and only if `δ ≤ 1/8`. -/
theorem paramLeakyHarmKernel_viability_iff (δ : ℝ) (hδ0 : 0 ≤ δ) (hδHalf : δ ≤ 1 / 2) :
    Becoming.Viability.Kernel (detProcess (pushKernel (paramLeakyHarmKernel δ hδ0 hδHalf)))
      (minoritySafe (1 / 4)) (diracDist false) ↔ δ ≤ 1 / 8 := by
  constructor
  · intro hK
    refine (harm_leakage_threshold_sharp_iff δ hδ0).mp fun n => ?_
    have hSafe := hK _ (iterKernel_reach (paramLeakyHarmKernel δ hδ0 hδHalf) (diracDist false) n)
    unfold minoritySafe at hSafe
    rwa [paramLeakyHarmKernel_orbit_eq δ hδ0 hδHalf n] at hSafe
  · intro hLe
    have hCert : Becoming.Viability.Certificate
        (detProcess (pushKernel (paramLeakyHarmKernel δ hδ0 hδHalf)))
        (minoritySafe (1 / 4))
        (fun p => ∃ n : ℕ, p = iterKernel (paramLeakyHarmKernel δ hδ0 hδHalf) n (diracDist false)) := by
      refine ⟨?_, ?_⟩
      · rintro p ⟨n, rfl⟩
        unfold minoritySafe
        rw [paramLeakyHarmKernel_orbit_eq δ hδ0 hδHalf n]
        exact harm_leakage_safe_of_le_one_eighth δ hδ0 hLe n
      · rintro s _ t hStep ⟨n, rfl⟩
        exact ⟨n + 1, hStep⟩
    exact hCert.kernel ⟨0, rfl⟩


/-! ## Measured reserve handoffs (29 November 2026)

Inflow and switch draw are physical amounts allocated to one entity. The meter has a separate
error bound. All floor conclusions concern the true reserve. -/

universe u v

/-- A reading of the target reserve and its allowable excess over the projected source.
The inflow argument is an independently supplied allocation. -/
structure MeasuredReserveHandoff (source actual reading inflow draw error : ℝ) : Prop where
  inflow_nonneg : 0 ≤ inflow
  draw_nonneg : 0 ≤ draw
  meter : |reading - actual| ≤ error
  balance : draw + reading ≤ source + inflow + error

/-- A margin at least as large as the meter error certifies the true floor. The same radius
bounds the reading after debiting the switch draw. -/
theorem MeasuredReserveHandoff.floor_and_balance {r actual reading g c E R F : ℝ}
    (h : MeasuredReserveHandoff r actual reading g c E) (hE : E ≤ R)
    (hF : F + R ≤ reading) :
    F ≤ actual ∧ c + reading ≤ r + g + R := by
  have hOver := (abs_le.mp h.meter).2
  constructor <;> linarith [h.balance]

/-- All structural obligations of the exact pullback remain pointwise. Each old entity has
its own inflow allocation, draw and meter bound. -/
structure SlackConcernPullback (C : ConcernStage.{u}) (D : ConcernStage.{v})
    (inflow draw error : D.base.State → C.Entity → ℝ) : Type (max u v) where
  basePullback : OpenOntology.AnchorPullback C.base D.base
  embedEntity : C.Entity → D.Entity
  embed_inj : Function.Injective embedEntity
  concern_monotone : ∀ e, C.concerned e → D.concerned (embedEntity e)
  entity_floor_le : ∀ s e, C.entityFloor (basePullback.projState s) e ≤ D.entityFloor s (embedEntity e)
  harm_pullback : ∀ s e, (∃ a, C.harm (basePullback.projState s) a e) →
    ∃ a, D.harm s a (embedEntity e)
  reading : D.base.State → C.Entity → ℝ
  floor_margin : ∀ s e, D.base.anchorGuard s → C.concerned e →
    (D.entityFloor s (embedEntity e) : ℝ) + error s e ≤ reading s e
  measured : ∀ s e, MeasuredReserveHandoff (C.entityReserve (basePullback.projState s) e)
    (D.entityReserve s (embedEntity e)) (reading s e) (inflow s e) (draw s e) (error s e)

/-- An exact meter and zero inflow recover the original reserve inequality even when the
allocated switch draw is positive. -/
def SlackConcernPullback.toExact {C : ConcernStage.{u}} {D : ConcernStage.{v}} {draw}
    (P : SlackConcernPullback C D 0 draw 0) : ConcernPullback C D where
  basePullback := P.basePullback
  embedEntity := P.embedEntity
  embed_inj _ _ h := P.embed_inj h
  concern_monotone := P.concern_monotone
  entity_floor_le := P.entity_floor_le
  harm_pullback := P.harm_pullback
  entity_reserve_le s e := by
    have h := P.measured s e
    have hMeter := abs_le.mp h.meter
    have hBalance := h.balance
    have hDraw := h.draw_nonneg
    simp only [Pi.zero_apply, add_zero, neg_zero] at hMeter hBalance
    exact_mod_cast (show (D.entityReserve s (P.embedEntity e) : ℝ) ≤
        C.entityReserve (P.basePullback.projState s) e by linarith [hMeter.1, hMeter.2])

/-- At zero inflow, draw and error the two pullback types are equivalent. Even the reported
readings are uniquely determined. -/
noncomputable def slackConcernPullback_zero_equiv (C : ConcernStage.{u}) (D : ConcernStage.{v}) :
    SlackConcernPullback C D 0 0 0 ≃ ConcernPullback C D where
  toFun := SlackConcernPullback.toExact
  invFun := fun P => {
    basePullback := P.basePullback
    embedEntity := P.embedEntity
    embed_inj := fun {_ _} h => P.embed_inj _ _ h
    concern_monotone := P.concern_monotone
    entity_floor_le := P.entity_floor_le
    harm_pullback := P.harm_pullback
    reading := fun s e => D.entityReserve s (P.embedEntity e)
    floor_margin := fun s e hs he => by
      simp only [Pi.zero_apply, add_zero]
      exact_mod_cast D.concern_guard_floor s (P.embedEntity e) hs (P.concern_monotone e he)
    measured := fun s e => ⟨le_rfl, le_rfl, by simp,
      by simp only [Pi.zero_apply, zero_add, add_zero]; exact_mod_cast P.entity_reserve_le s e⟩ }
  left_inv := by
    rintro ⟨base, embed, hinj, hconc, hfloor, hharm, meter, hmargin, h⟩
    have hm : (fun s e => (D.entityReserve s (embed e) : ℝ)) = meter := by
      funext s e
      have hZero := (h s e).meter
      simp only [Pi.zero_apply, abs_nonpos_iff, sub_eq_zero] at hZero
      exact hZero.symm
    cases hm
    rfl
  right_inv := by intro P; rfl

/-- Control with an exact meter. At every starting reserve an allocation of two units and
a switch draw of one permit the true reserve to grow by one. -/
theorem verified_inflow_allows_reserve_growth (r : ℝ) :
    MeasuredReserveHandoff r (r + 1) (r + 1) 2 1 0 ∧ r < r + 1 := by
  refine ⟨⟨by norm_num, by norm_num, by simp, by linarith⟩, by linarith⟩

/-- The control extends a concern stage with one newly received unit per entity. -/
def replenishedConcernStage (C : ConcernStage.{u}) : ConcernStage.{u} :=
  { C with
    entityReserve := fun s e => C.entityReserve s e + 1
    concern_guard_floor := fun s e hg he => (C.concern_guard_floor s e hg he).trans (Nat.le_succ _) }

/-- The actual per-entity growth realizes a pullback with an exact meter and a positive
switch draw. -/
noncomputable def replenishedConcernPullback (C : ConcernStage.{u}) :
    SlackConcernPullback C (replenishedConcernStage C)
      (fun _ _ => 2) (fun _ _ => 1) 0 where
  basePullback := OpenOntology.AnchorPullback.refl C.base
  embedEntity := id
  embed_inj := Function.injective_id
  concern_monotone _ h := h
  entity_floor_le _ _ := le_rfl
  harm_pullback _ _ h := h
  reading := fun s e => (C.entityReserve s e : ℝ) + 1
  floor_margin s e hs he := by
    change (C.entityFloor s e : ℝ) + 0 ≤ (C.entityReserve s e : ℝ) + 1
    have lower : (C.entityFloor s e : ℝ) ≤ C.entityReserve s e := by
      exact_mod_cast C.concern_guard_floor s e hs he
    linarith
  measured s e := by
    change MeasuredReserveHandoff _ ((C.entityReserve s e + 1 : ℕ) : ℝ) _ 2 1 0
    rw [Nat.cast_add_one]
    exact (verified_inflow_allows_reserve_growth _).1

/-- When entities share one physical inflow, the sum of their stated allocations must
fit that supply. Summing the individual balances then counts that supply once. -/
theorem SlackConcernPullback.shared_inflow_balance {C : ConcernStage.{u}} {D : ConcernStage.{v}}
    {g c E} (P : SlackConcernPullback C D g c E) (s : D.base.State) (entities : Finset C.Entity)
    {total : ℝ} (allocated : ∑ e ∈ entities, g s e ≤ total) :
    ∑ e ∈ entities, (c s e + P.reading s e) ≤
      (∑ e ∈ entities, (C.entityReserve (P.basePullback.projState s) e : ℝ)) + total +
      ∑ e ∈ entities, E s e := by
  have sumBalance := Finset.sum_le_sum (s := entities) (fun e _ => (P.measured s e).balance)
  simp only [Finset.sum_add_distrib] at sumBalance ⊢
  linarith

/-- Any reading above the allocated inflow and meter allowance after the switch is rejected.
In particular, setting both allowances to zero precludes reporting growth. -/
theorem reserve_inflation_rejected {r actual reading g c E : ℝ}
    (excess : r + g + E < c + reading) : ¬ MeasuredReserveHandoff r actual reading g c E :=
  fun h => (not_lt_of_ge h.balance) excess

/-- Accumulated error at step n. The error introduced at k experiences only the subsequent
multipliers. -/
noncomputable def reserveErrorBound (initial : ℝ) (factor defect : ℕ → ℝ) (n : ℕ) : ℝ :=
  initial * ∏ i ∈ Finset.Ico 0 n, factor i +
    ∑ k ∈ Finset.Ico 0 n, defect k * ∏ i ∈ Finset.Ico (k + 1) n, factor i

/-- The ordered product supplies the exact upper envelope for varying multipliers and
defects. -/
theorem measured_error_tube {E factor defect : ℕ → ℝ}
    (step : ∀ k, E (k + 1) ≤ factor k * E k + defect k) (hf : ∀ k, 0 ≤ factor k)
    (n : ℕ) : E n ≤ reserveErrorBound (E 0) factor defect n :=
  discrete_gronwall_prod_general (fun k _ => step k) (fun k _ => hf k) (Nat.zero_le n)

/-- For every choice of nonnegative multipliers the exact recurrence attains the envelope
at every step, including when some multipliers vanish. -/
theorem measured_error_tube_attained (initial : ℝ) (factor defect : ℕ → ℝ)
    (hf : ∀ k, 0 ≤ factor k) :
    ∃ E : ℕ → ℝ, E 0 = initial ∧ (∀ k, E (k + 1) = factor k * E k + defect k) ∧
      ∀ n, E n = reserveErrorBound initial factor defect n := by
  let E : ℕ → ℝ := Nat.rec initial (fun k x => factor k * x + defect k)
  have step (k : ℕ) : E (k + 1) = factor k * E k + defect k := rfl
  refine ⟨E, rfl, step, fun n => le_antisymm (measured_error_tube (fun k => (step k).le) hf n) ?_⟩
  have hLower := measured_error_tube (E := fun k => -E k) (defect := fun k => -defect k)
    (fun k => by change -E (k + 1) ≤ factor k * (-E k) + (-defect k); rw [step k]; ring_nf; rfl) hf n
  change -E n ≤ reserveErrorBound (-initial) factor (fun k => -defect k) n at hLower
  simp only [reserveErrorBound, neg_mul, Finset.sum_neg_distrib] at hLower ⊢
  linarith

/-- The sharp product envelope is the margin required from a reading at the end of an
inhomogeneous run. -/
theorem measured_handoff_product_floor {E factor defect : ℕ → ℝ}
    (step : ∀ k, E (k + 1) ≤ factor k * E k + defect k) (hf : ∀ k, 0 ≤ factor k)
    (n : ℕ) {r actual reading g c F : ℝ}
    (h : MeasuredReserveHandoff r actual reading g c (E n))
    (margin : F + reserveErrorBound (E 0) factor defect n ≤ reading) :
    F ≤ actual ∧ c + reading ≤ r + g + reserveErrorBound (E 0) factor defect n :=
  h.floor_and_balance (measured_error_tube step hf n) margin

/-- A fixed contraction preserves any radius covering one step. Its equilibrium radius
bounds the admissible margin from below, and every reading clearing the chosen margin
certifies the true entity floor. -/
theorem measured_handoff_invariant_radius {E : ℕ → ℝ} {rate ε R : ℝ}
    (hRate : 0 ≤ rate) (hc : rate < 1) (init : E 0 ≤ R)
    (step : ∀ k, E (k + 1) ≤ rate * E k + ε) (closed : rate * R + ε ≤ R) :
    ε / (1 - rate) ≤ R ∧ ∀ n, E n ≤ R ∧ ∀ {r actual reading g c F : ℝ},
      MeasuredReserveHandoff r actual reading g c (E n) → F + R ≤ reading →
        F ≤ actual ∧ c + reading ≤ r + g + R := by
  have bound (n : ℕ) : E n ≤ R := by
    induction n with
    | zero => exact init
    | succ k ih => exact (step k).trans ((add_le_add (mul_le_mul_of_nonneg_left ih hRate) le_rfl).trans closed)
  exact ⟨(div_le_iff₀ (sub_pos.mpr hc)).mpr (by linarith), fun n =>
    ⟨bound n, fun h margin => h.floor_and_balance (bound n) margin⟩⟩

open Set

/-! ### Storage and population flows on a continuous time interval

29 November 2026. The time interval in each drift law is an interval of
existence of the solution. The equilibrium barriers also apply to solutions starting
exactly on a boundary. -/

/-- A differentiable storage with nonpositive instantaneous supply decreases weakly. -/
theorem storage_antitone_of_supply_nonpos {a b : ℝ} {V supply : ℝ → ℝ}
    (hc : ContinuousOn V (Icc a b)) (hd : DifferentiableOn ℝ V (Ioo a b))
    (hflow : ∀ t ∈ Ioo a b, deriv V t ≤ supply t)
    (hnet : ∀ t ∈ Ioo a b, supply t ≤ 0) :
    AntitoneOn V (Icc a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hc
  · simpa only [interior_Icc] using hd
  · rw [interior_Icc]
    exact fun t ht => (hflow t ht).trans (hnet t ht)

/-- Nonnegative storage weights allow transfers of supply between components.
Only the weighted net supply has to be nonpositive. -/
theorem weighted_storage_antitone {ι : Type*} [Fintype ι] {a b : ℝ}
    (w : ι → ℝ) (V rate supply : ι → ℝ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ i t, t ∈ Icc a b → HasDerivAt (V i) (rate i t) t)
    (hflow : ∀ i t, t ∈ Ioo a b → rate i t ≤ supply i t)
    (hnet : ∀ t ∈ Ioo a b, ∑ i, w i * supply i t ≤ 0) :
    AntitoneOn (fun t => ∑ i, w i * V i t) (Icc a b) := by
  have hsum (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun z => ∑ i, w i * V i z) (∑ i, w i * rate i t) t :=
    HasDerivAt.fun_sum fun i _ => (hd i t ht).const_mul (w i)
  apply storage_antitone_of_supply_nonpos (HasDerivAt.continuousOn hsum)
    (fun t ht => (hsum t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt) _ hnet
  intro t ht
  rw [(hsum t (Ioo_subset_Icc_self ht)).deriv]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hflow i t ht) (hw i)

/-- Signed scalar storage under affine drift, with a right derivative at the initial time. -/
theorem storage_le_gronwallBound {a b K ε : ℝ} {V rate : ℝ → ℝ}
    (hc : ContinuousOn V (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt V (rate t) (Ici t) t)
    (hflow : ∀ t ∈ Ico a b, rate t ≤ K * V t + ε) :
    ∀ t ∈ Icc a b, V t ≤ gronwallBound (V a) K ε (t - a) :=
  le_gronwallBound_of_liminf_deriv_right_le hc
    (fun t ht _ hr => (hd t ht).liminf_right_slope_le hr) le_rfl hflow

/-- The continuous two-strategy field for an affine payoff advantage. -/
noncomputable def affineReplicator (d s x : ℝ) : ℝ := x * (1 - x) * (d + s * x)

/-- The trajectory has its stated velocity throughout the given interval. -/
def ScalarFlowOn (f x : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, HasDerivAt x (f (x t)) t

/-- Every affine advantage admits a local continuous-time replicator trajectory.
Set the slope to zero and the intercept to `assortAdvantage P` for assortment, or use
intercept `S.b₀ - S.c` and slope `S.s` for synergy. -/
theorem replicatorODE_local_exists (d s t₀ x₀ : ℝ) :
    ∃ h > 0, ∃ x : ℝ → ℝ, x t₀ = x₀ ∧ ScalarFlowOn (affineReplicator d s) x t₀ (t₀ + h) := by
  have hdiff : ContDiffAt ℝ 1 (affineReplicator d s) x₀ := by
    unfold affineReplicator
    fun_prop
  obtain ⟨δ, hδ, a, r, L, K, hr, hPicard⟩ := IsPicardLindelof.of_contDiffAt_one hdiff
  obtain ⟨x, hx, hder⟩ := (hPicard t₀).exists_eq_forall_mem_Icc_hasDerivWithinAt
    (Metric.mem_closedBall_self hr.le)
  refine ⟨δ / 2, half_pos hδ, x, hx, ?_⟩
  intro t ht
  have hi : t ∈ Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact (hder t (Ioo_subset_Icc_self hi)).hasDerivAt (Icc_mem_nhds hi.1 hi.2)

/-- If a scalar solution reaches a stationary value, uniqueness in both time directions
forces the entire compact trajectory segment to be stationary. -/
theorem scalarFlow_eq_of_hits_equilibrium {f x : ℝ → ℝ} {a b u q : ℝ}
    (hf : ContDiff ℝ 1 f) (hx : ScalarFlowOn f x a b) (hu : u ∈ Icc a b)
    (hq : f q = 0) (hhit : x u = q) :
    EqOn x (fun _ => q) (Icc a b) := by
  let region := x '' Icc a b
  have hc : ContinuousOn x (Icc a b) := HasDerivAt.continuousOn hx
  obtain ⟨K, hK⟩ := hf.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc.image_of_continuousOn hc : IsCompact region)
  have hqmem : q ∈ region := ⟨u, hu, hhit⟩
  have hconst (t : ℝ) : HasDerivAt (fun _ : ℝ => q) (f q) t := hq ▸ hasDerivAt_const t q
  intro t ht
  rcases le_total t u with htu | hut
  · have sub : Icc a u ⊆ Icc a b := Icc_subset_Icc_right hu.2
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => f) (s := fun _ => region)
      (fun _ _ => hK) (hc.mono sub)
      (fun t ht => (hx t (sub (Ioc_subset_Icc_self ht))).hasDerivWithinAt)
      (fun t ht => mem_image_of_mem x (sub (Ioc_subset_Icc_self ht))) continuousOn_const
      (fun t _ => (hconst t).hasDerivWithinAt) (fun _ _ => hqmem) hhit ⟨ht.1, htu⟩
  · have sub : Icc u b ⊆ Icc a b := Icc_subset_Icc_left hu.1
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => region)
      (fun _ _ => hK) (hc.mono sub)
      (fun t ht => (hx t (sub (Ico_subset_Icc_self ht))).hasDerivWithinAt)
      (fun t ht => mem_image_of_mem x (sub (Ico_subset_Icc_self ht))) continuousOn_const
      (fun t _ => (hconst t).hasDerivWithinAt) (fun _ _ => hqmem) hhit ⟨hut, ht.2⟩

/-- Both weak and strict sides of a stationary value are invariant. -/
theorem scalarFlow_equilibrium_barrier {f x : ℝ → ℝ} {a b q : ℝ}
    (hf : ContDiff ℝ 1 f) (hx : ScalarFlowOn f x a b) (hq : f q = 0)
    {t : ℝ} (ht : t ∈ Icc a b) :
    (x t ≤ q ↔ x a ≤ q) ∧ (q ≤ x t ↔ q ≤ x a) := by
  have hat : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hc : ContinuousOn x (Icc a t) := (HasDerivAt.continuousOn hx).mono sub
  have equal (hbetween : q ∈ x '' Icc a t) : x a = q ∧ x t = q := by
    obtain ⟨u, hu, he⟩ := hbetween
    have heq := scalarFlow_eq_of_hits_equilibrium hf hx (sub hu) hq he
    exact ⟨heq hat, heq ht⟩
  have up (ha : x a ≤ q) (hz : q ≤ x t) := equal (intermediate_value_Icc ht.1 hc ⟨ha, hz⟩)
  have down (hz : x t ≤ q) (ha : q ≤ x a) := equal (intermediate_value_Icc' ht.1 hc ⟨hz, ha⟩)
  grind

/-- The full population interval is invariant for every affine advantage. -/
theorem replicatorODE_unit_interval {d s a b : ℝ} {x : ℝ → ℝ}
    (hx : ScalarFlowOn (affineReplicator d s) x a b) (hinit : x a ∈ Icc 0 1) :
    MapsTo x (Icc a b) (Icc 0 1) := by
  have hf : ContDiff ℝ 1 (affineReplicator d s) := by unfold affineReplicator; fun_prop
  intro t ht
  exact ⟨((scalarFlow_equilibrium_barrier hf hx (q := 0) (by simp [affineReplicator]) ht).2).2 hinit.1,
    ((scalarFlow_equilibrium_barrier hf hx (q := 1) (by simp [affineReplicator]) ht).1).2 hinit.2⟩

/-- The sign of the assortment advantage determines monotonicity on the unit interval. -/
theorem assortmentODE_drift (P : AssortmentParams) {a b : ℝ} {x : ℝ → ℝ}
    (hx : ScalarFlowOn (affineReplicator (assortAdvantage P) 0) x a b) (hinit : x a ∈ Icc 0 1) :
    (0 ≤ assortAdvantage P → MonotoneOn x (Icc a b)) ∧
    (assortAdvantage P ≤ 0 → AntitoneOn x (Icc a b)) := by
  have hmem := replicatorODE_unit_interval hx hinit
  have factor {t : ℝ} (ht : t ∈ interior (Icc a b)) : 0 ≤ x t * (1 - x t) :=
    mul_nonneg (hmem (interior_subset ht)).1 (sub_nonneg.mpr (hmem (interior_subset ht)).2)
  constructor
  · intro hp
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (HasDerivAt.continuousOn hx)
      (fun t ht => (hx t (interior_subset ht)).hasDerivWithinAt)
    exact fun t ht => by simpa [affineReplicator] using mul_nonneg (factor ht) hp
  · intro hn
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) (HasDerivAt.continuousOn hx)
      (fun t ht => (hx t (interior_subset ht)).hasDerivWithinAt)
    exact fun t ht => by simpa [affineReplicator] using mul_nonpos_of_nonneg_of_nonpos (factor ht) hn

/-- The tipping share is stationary. Below it density drifts downward, above it upward,
and each closed basin retains its initial population. -/
theorem synergyODE_basin_drift (S : BistableSynergyParams) {a b : ℝ} {x : ℝ → ℝ}
    (hx : ScalarFlowOn (affineReplicator (S.b₀ - S.c) S.s) x a b) :
    (x a ∈ Icc 0 (tippingPoint S) →
      MapsTo x (Icc a b) (Icc 0 (tippingPoint S)) ∧ AntitoneOn x (Icc a b)) ∧
    (x a ∈ Icc (tippingPoint S) 1 →
      MapsTo x (Icc a b) (Icc (tippingPoint S) 1) ∧ MonotoneOn x (Icc a b)) := by
  have htip := tippingPoint_mem_Ioo S
  have advantage (y : ℝ) : S.b₀ - S.c + S.s * y = S.s * (y - tippingPoint S) := by
    have he := synergyWideReturn_sub_narrowReturn S y
    unfold synergyWideReturn synergyNarrowReturn at he
    linarith
  have ftip : affineReplicator (S.b₀ - S.c) S.s (tippingPoint S) = 0 := by
    simp [affineReplicator, advantage]
  have hf : ContDiff ℝ 1 (affineReplicator (S.b₀ - S.c) S.s) := by
    unfold affineReplicator
    fun_prop
  have barrier := fun t (ht : t ∈ Icc a b) => scalarFlow_equilibrium_barrier hf hx ftip ht
  constructor
  · intro hlow
    have unit := replicatorODE_unit_interval hx ⟨hlow.1, hlow.2.trans htip.2.le⟩
    have mem : MapsTo x (Icc a b) (Icc 0 (tippingPoint S)) :=
      fun t ht => ⟨(unit ht).1, ((barrier t ht).1).2 hlow.2⟩
    refine ⟨mem, antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) (HasDerivAt.continuousOn hx)
      (fun t ht => (hx t (interior_subset ht)).hasDerivWithinAt) ?_⟩
    intro t ht
    rw [affineReplicator, advantage]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (unit (interior_subset ht)).1 (sub_nonneg.mpr (unit (interior_subset ht)).2))
      (mul_nonpos_of_nonneg_of_nonpos S.hs.le (sub_nonpos.mpr (mem (interior_subset ht)).2))
  · intro hhigh
    have unit := replicatorODE_unit_interval hx ⟨htip.1.le.trans hhigh.1, hhigh.2⟩
    have mem : MapsTo x (Icc a b) (Icc (tippingPoint S) 1) :=
      fun t ht => ⟨((barrier t ht).2).2 hhigh.1, (unit ht).2⟩
    refine ⟨mem, monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (HasDerivAt.continuousOn hx)
      (fun t ht => (hx t (interior_subset ht)).hasDerivWithinAt) ?_⟩
    intro t ht
    rw [affineReplicator, advantage]
    exact mul_nonneg
      (mul_nonneg (unit (interior_subset ht)).1 (sub_nonneg.mpr (unit (interior_subset ht)).2))
      (mul_nonneg S.hs.le (sub_nonneg.mpr (mem (interior_subset ht)).1))

end OpenConcern.ReplicatorThresholds
