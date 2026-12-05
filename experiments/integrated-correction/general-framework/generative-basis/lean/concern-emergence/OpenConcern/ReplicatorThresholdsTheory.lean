import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import OperationalSpace.ContinuousDissipative
import OpenConcern.Core
import OpenOntology.ContinuousCondensation
import OperationalSpace.Base
import ObservationalChannels.ObservationalFidelity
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
open OperationalSpace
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


end OpenConcern.ReplicatorThresholds
