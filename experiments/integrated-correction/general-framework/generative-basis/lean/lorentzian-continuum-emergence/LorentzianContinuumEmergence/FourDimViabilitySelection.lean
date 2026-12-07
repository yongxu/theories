import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic
import Becoming.Kernel.Modal

/-!
# Stage 4 Analytic: Weyl Degrees of Freedom, Bertrand Effective Potential & Exact `D = 3 + 1` Uniqueness (`FourDimViabilitySelection`)

Formalizes the Stage 4 algebraic and calculus selection of `(3 + 1)` spacetime dimension:

1. **Weyl Tensor Degrees of Freedom (`weylComponents`):**
   `weylComponents D = D * (D + 1) * (D + 2) * (D - 3) / 12` (the exact count of independent
   components of the algebraic Weyl curvature tensor in `D`-dimensional spacetime), proving
   `twelve_dvd_weyl_numerator`, `weylComponents_three_eq_zero` (`W(3) = 0`),
   `weylComponents_four_eq_ten` (`W(4) = 10`), and `weylComponents_pos_iff_ge_four`
   (`0 < W(D) ↔ 4 ≤ D`).
2. **Keplerian Effective Potential & Orbital Stability (`effPot`):**
   For spatial dimension `d`, angular momentum `L`, and gravitational coupling `k`, defines
   `effPot d L k r = L^2 / (2 * r^2) - k / r^(d - 2)` and proves via Mathlib `HasDerivAt`:
   - `effective_potential_first_deriv`: `HasDerivAt (effPot d L k) (effPotDeriv1 d L k r) r`
   - `effective_potential_second_deriv`: `HasDerivAt (effPotDeriv1 d L k) (effPotDeriv2 d L k r) r`
   - `effective_potential_second_deriv_at_orbit`: at a circular equilibrium `effPotDeriv1 d L k r₀ = 0`
     (`d ≥ 2`, `r₀ ≠ 0`), `effPotDeriv2 d L k r₀ = ((4 - (d : ℝ)) * ((d : ℝ) - 2) * k) / r₀ ^ d`
   - `stable_bound_orbit_iff_spatial_dim_three`: for `d ≥ 3` (`k > 0, r₀ > 0`),
     `0 < effPotDeriv2 d L k r₀ ↔ d = 3`, with explicit instability witnesses at `d = 4`
     (`effPotDeriv2 = 0`, marginal) and `d ≥ 5` (`effPotDeriv2 < 0`, strictly unstable).
3. **Exact `D = 3 + 1` Uniqueness & Conditional Boundary:**
   - `spacetime_4d_unique_viable_gravity_dimension`: `D = d + 1 = 4` is the unique spacetime
     dimension admitting both propagating Weyl curvature (`0 < weylComponents (d + 1)`) and
     a strictly stable bound orbit (`0 < effPotDeriv2 d L k r₀`), witnessed explicitly at
     `(d, L, k, r₀) = (3, 1, 1, 1)`.
   - `dimension_selection_conditional_not_absolute`: via `Becoming.Kernel.Modal.ParamIndep`,
     proves that the conditional viability biconditional never unconditionally entails any
     normative or anthropic choice axiom.

Scope & Limitations (`Not proved`): proves exact `D = 3 + 1` uniqueness *conditionally* on
propagating Einsteinian Weyl degrees of freedom (`4 ≤ D`) plus stable Newtonian/Keplerian
circular orbits (`d = 3`); does not assert `D = 4` unconditionally without those viability
criteria (`dimension_selection_conditional_not_absolute`).
-/

namespace LorentzianContinuumEmergence

noncomputable section

/-! ## 1. Weyl Tensor Independent Component Count `W(D)` -/

/-- Number of independent algebraic components of the Weyl curvature tensor in `D` spacetime
dimensions: `D * (D + 1) * (D + 2) * (D - 3) / 12` (valid for `D ≥ 3`; `0` for `D < 3`). -/
def weylComponents (D : ℕ) : ℕ :=
  D * (D + 1) * (D + 2) * (D - 3) / 12

theorem twelve_dvd_weyl_numerator (D : ℕ) :
    12 ∣ D * (D + 1) * (D + 2) * (D - 3) := by
  by_cases hD : D < 3
  · have hsub : D - 3 = 0 := Nat.sub_eq_zero_of_le (by omega)
    simp [hsub]
  · rw [Nat.dvd_iff_mod_eq_zero]
    have hD3 : 3 ≤ D := by omega
    have hmod_sub : (D - 3) % 12 = (D % 12 + 9) % 12 := by
      have h1 : D - 3 + 12 = D + 9 := by omega
      rw [← Nat.add_mod_right (D - 3) 12, h1, Nat.add_mod]
    have h1 : (D + 1) % 12 = (D % 12 + 1) % 12 := by
      rw [Nat.add_mod]
    have h2 : (D + 2) % 12 = (D % 12 + 2) % 12 := by
      rw [Nat.add_mod]
    rw [Nat.mul_mod, Nat.mul_mod (D * (D + 1)) (D + 2), Nat.mul_mod D (D + 1),
      h1, h2, hmod_sub]
    have hfin : ∀ r : Fin 12,
        (((r.val * ((r.val + 1) % 12)) % 12 * ((r.val + 2) % 12)) % 12 *
          ((r.val + 9) % 12)) % 12 = 0 := by
      decide
    exact hfin ⟨D % 12, Nat.mod_lt D (by decide)⟩

theorem weylComponents_three_eq_zero : weylComponents 3 = 0 := by
  decide

theorem weylComponents_four_eq_ten : weylComponents 4 = 10 := by
  decide

theorem weylComponents_pos_iff_ge_four (D : ℕ) :
    0 < weylComponents D ↔ 4 ≤ D := by
  constructor
  · intro hpos
    by_contra hlt
    have hle3 : D ≤ 3 := by omega
    have hsub : D - 3 = 0 := Nat.sub_eq_zero_of_le hle3
    simp [weylComponents, hsub] at hpos
  · intro hge4
    have hnum : 120 ≤ D * (D + 1) * (D + 2) * (D - 3) := by
      have h1 : 4 ≤ D := hge4
      have h2 : 5 ≤ D + 1 := by omega
      have h3 : 6 ≤ D + 2 := by omega
      have h4 : 1 ≤ D - 3 := by omega
      calc 120 = 4 * 5 * 6 * 1 := by norm_num
        _ ≤ D * (D + 1) * (D + 2) * (D - 3) := by gcongr
    unfold weylComponents
    omega

/-! ## 2. `d`-Dimensional Keplerian Effective Potential & Orbital Stability -/

/-- Radial effective potential in `d` spatial dimensions (`1 / r^(d - 2)` harmonic Green's
law): `V_eff(r) = L^2 / (2 * r^2) - k / r^(d - 2)`. -/
def effPot (d : ℕ) (L k r : ℝ) : ℝ :=
  L ^ 2 / (2 * r ^ 2) - k / r ^ (d - 2)

/-- First radial derivative of `effPot d L k`:
`V_eff'(r) = -L^2 / r^3 + (d - 2) * k / r^(d - 1)`. -/
def effPotDeriv1 (d : ℕ) (L k r : ℝ) : ℝ :=
  -(L ^ 2 / r ^ 3) + ((d - 2 : ℕ) : ℝ) * k / r ^ (d - 1)

/-- Second radial derivative of `effPot d L k`:
`V_eff''(r) = 3 * L^2 / r^4 - (d - 2) * (d - 1) * k / r^d`. -/
def effPotDeriv2 (d : ℕ) (L k r : ℝ) : ℝ :=
  3 * L ^ 2 / r ^ 4 - ((d - 2 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) * k / r ^ d

theorem hasDerivAt_inv_pow_nat (m : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => 1 / x ^ m) (-((m : ℝ) / r ^ (m + 1))) r := by
  rcases m with _ | m
  · simp only [pow_zero, div_one, Nat.cast_zero, zero_div, neg_zero]
    exact hasDerivAt_const r (1 : ℝ)
  · have hpow := hasDerivAt_pow (m + 1) r
    have hinv := hpow.inv (pow_ne_zero (m + 1) hr)
    convert hinv using 1
    · ext x
      simp [one_div]
    · have hpow_eq : (r ^ (m + 1)) ^ 2 = r ^ m * r ^ (m + 1 + 1) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      simp only [Nat.add_sub_cancel]
      field_simp [hr, pow_ne_zero (m + 1) hr]
      rw [hpow_eq]
      ring

/-- **First Derivative of Effective Potential (`effective_potential_first_deriv`):**
Proved via Mathlib `HasDerivAt` for every spatial dimension `d : ℕ` and `r ≠ 0`. -/
theorem effective_potential_first_deriv (d : ℕ) (L k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (effPot d L k) (effPotDeriv1 d L k r) r := by
  have hterm1 : HasDerivAt (fun x : ℝ => L ^ 2 / (2 * x ^ 2)) (-(L ^ 2 / r ^ 3)) r := by
    have h := (hasDerivAt_inv_pow_nat 2 hr).const_mul (L ^ 2 / 2)
    convert h using 1
    · ext x
      ring
    · ring
  have hterm2 : HasDerivAt (fun x : ℝ => k / x ^ (d - 2))
      (-(((d - 2 : ℕ) : ℝ) * k / r ^ (d - 1))) r := by
    by_cases hd : d ≤ 2
    · have hsub : d - 2 = 0 := Nat.sub_eq_zero_of_le hd
      simp only [hsub, pow_zero, div_one, Nat.cast_zero, zero_mul, zero_div, neg_zero]
      exact hasDerivAt_const r k
    · have hd3 : 3 ≤ d := by omega
      have hpow_idx : d - 2 + 1 = d - 1 := by omega
      have h := (hasDerivAt_inv_pow_nat (d - 2) hr).const_mul k
      convert h using 1
      · ext x
        ring
      · rw [hpow_idx]
        ring
  have hsub := hterm1.sub hterm2
  convert hsub using 1
  unfold effPotDeriv1
  ring

/-- **Second Derivative of Effective Potential (`effective_potential_second_deriv`):**
Proved via Mathlib `HasDerivAt` for every spatial dimension `d : ℕ` and `r ≠ 0`. -/
theorem effective_potential_second_deriv (d : ℕ) (L k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (effPotDeriv1 d L k) (effPotDeriv2 d L k r) r := by
  have hterm1 : HasDerivAt (fun x : ℝ => -(L ^ 2 / x ^ 3)) (3 * L ^ 2 / r ^ 4) r := by
    have h := (hasDerivAt_inv_pow_nat 3 hr).const_mul (-(L ^ 2))
    convert h using 1
    · ext x
      ring
    · ring
  have hterm2 : HasDerivAt (fun x : ℝ => ((d - 2 : ℕ) : ℝ) * k / x ^ (d - 1))
      (-(((d - 2 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) * k / r ^ d)) r := by
    by_cases hd : d ≤ 2
    · have hsub : d - 2 = 0 := Nat.sub_eq_zero_of_le hd
      simp only [hsub, Nat.cast_zero, zero_mul, zero_div, neg_zero]
      exact hasDerivAt_const r (0 : ℝ)
    · have hd3 : 3 ≤ d := by omega
      have hpow_idx : d - 1 + 1 = d := by omega
      have h := (hasDerivAt_inv_pow_nat (d - 1) hr).const_mul (((d - 2 : ℕ) : ℝ) * k)
      convert h using 1
      · ext x
        ring
      · rw [hpow_idx]
        ring
  have hadd := hterm1.add hterm2
  convert hadd using 1

/-- **Second Derivative at Circular Equilibrium Orbit (`effective_potential_second_deriv_at_orbit`):**
At any circular orbit radius `r₀` satisfying `effPotDeriv1 d L k r₀ = 0` (`d ≥ 2`),
`effPotDeriv2 d L k r₀ = ((4 - (d : ℝ)) * ((d : ℝ) - 2) * k) / r₀ ^ d`. -/
theorem effective_potential_second_deriv_at_orbit
    {d : ℕ} (hd : 2 ≤ d) {L k r₀ : ℝ}
    (horbit : effPotDeriv1 d L k r₀ = 0) :
    effPotDeriv2 d L k r₀ = ((4 - (d : ℝ)) * ((d : ℝ) - 2) * k) / r₀ ^ d := by
  have hL2 : L ^ 2 / r₀ ^ 3 = ((d - 2 : ℕ) : ℝ) * k / r₀ ^ (d - 1) := by
    unfold effPotDeriv1 at horbit
    linarith
  have hd1 : d - 1 + 1 = d := by omega
  have hL2_r4 : L ^ 2 / r₀ ^ 4 = ((d - 2 : ℕ) : ℝ) * k / r₀ ^ d := by
    calc L ^ 2 / r₀ ^ 4 = (L ^ 2 / r₀ ^ 3) / r₀ := by
          rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ]
          ring
      _ = (((d - 2 : ℕ) : ℝ) * k / r₀ ^ (d - 1)) / r₀ := by rw [hL2]
      _ = ((d - 2 : ℕ) : ℝ) * k / (r₀ ^ (d - 1) * r₀) := by ring
      _ = ((d - 2 : ℕ) : ℝ) * k / r₀ ^ d := by rw [← pow_succ, hd1]
  have hd_sub1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    have h1 : 1 ≤ d := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hd_sub2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
    rw [Nat.cast_sub hd, Nat.cast_two]
  unfold effPotDeriv2
  rw [show 3 * L ^ 2 / r₀ ^ 4 = 3 * (L ^ 2 / r₀ ^ 4) by ring, hL2_r4, hd_sub1, hd_sub2]
  ring

/-- **Spatial Dimension `d = 3` Equivalence & Instability Witnesses (`stable_bound_orbit_iff_spatial_dim_three`):**
For `d ≥ 3` (`k > 0, r₀ > 0`) at a circular equilibrium `effPotDeriv1 d L k r₀ = 0`, strict orbital
stability `0 < effPotDeriv2 d L k r₀` holds iff `d = 3`, while `d = 4` has zero curvature and
`d ≥ 5` has strictly negative curvature. -/
theorem stable_bound_orbit_iff_spatial_dim_three
    {d : ℕ} (hd : 3 ≤ d) {L k r₀ : ℝ} (hk : 0 < k) (hr₀ : 0 < r₀)
    (horbit : effPotDeriv1 d L k r₀ = 0) :
    (0 < effPotDeriv2 d L k r₀ ↔ d = 3) ∧
      (d = 4 → effPotDeriv2 d L k r₀ = 0) ∧
      (5 ≤ d → effPotDeriv2 d L k r₀ < 0) := by
  have hd2 : 2 ≤ d := by omega
  have heq := effective_potential_second_deriv_at_orbit hd2 horbit
  have hrpow : 0 < r₀ ^ d := pow_pos hr₀ d
  have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hdk_pos : 0 < ((d : ℝ) - 2) * k := mul_pos hd2_pos hk
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hpos
      rw [heq, div_pos_iff_of_pos_right hrpow] at hpos
      have hmul : 0 < 4 - (d : ℝ) := by
        rw [mul_assoc] at hpos
        by_contra hle
        have hle0 : 4 - (d : ℝ) ≤ 0 := le_of_not_gt hle
        have := mul_nonpos_of_nonpos_of_nonneg hle0 hdk_pos.le
        linarith
      have hd_lt4 : d < 4 := by
        by_contra hge
        have : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 4 ≤ d)
        linarith
      omega
    · intro hd3
      subst hd3
      rw [heq]
      positivity
  · intro hd4
    subst hd4
    rw [heq]
    norm_num
  · intro hd5
    rw [heq]
    have hd_gt4 : (4 : ℝ) - (d : ℝ) < 0 := by
      have : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd5
      linarith
    have hnum_neg : (4 - (d : ℝ)) * ((d : ℝ) - 2) * k < 0 := by
      rw [mul_assoc]
      exact mul_neg_of_neg_of_pos hd_gt4 hdk_pos
    exact div_neg_of_neg_of_pos hnum_neg hrpow

/-! ## 3. Exact `D = 3 + 1` Spacetime Uniqueness & Conditional Boundary -/

/-- **Exact `D = 3 + 1` Viability Selection (`spacetime_4d_unique_viable_gravity_dimension`):**
Among all spacetime dimensions `D = d + 1`, `D = 4` (`d = 3`) is the unique dimension
simultaneously supporting propagating gravitational Weyl degrees of freedom
(`0 < weylComponents (d + 1)`) and a strictly stable circular Keplerian orbit
(`0 < effPotDeriv2 d L k r₀` at equilibrium `effPotDeriv1 d L k r₀ = 0` with `k > 0, r₀ > 0`),
with explicit inhabited witness at `(d, L, k, r₀) = (3, 1, 1, 1)`. -/
theorem spacetime_4d_unique_viable_gravity_dimension :
    (∀ (d : ℕ) (L k r₀ : ℝ), 0 < k → 0 < r₀ → effPotDeriv1 d L k r₀ = 0 →
      (0 < weylComponents (d + 1) ∧ 0 < effPotDeriv2 d L k r₀ ↔ d + 1 = 4)) ∧
      (weylComponents (3 + 1) = 10 ∧ effPotDeriv1 3 1 1 1 = 0 ∧ 0 < effPotDeriv2 3 1 1 1) := by
  refine ⟨?_, ?_⟩
  · intro d L k r₀ hk hr₀ horbit
    constructor
    · rintro ⟨hweyl, hpot⟩
      have hge4 : 4 ≤ d + 1 := (weylComponents_pos_iff_ge_four (d + 1)).mp hweyl
      have hd3 : 3 ≤ d := by omega
      have hstab := (stable_bound_orbit_iff_spatial_dim_three hd3 hk hr₀ horbit).1.mp hpot
      omega
    · intro h4
      have hd3 : d = 3 := by omega
      subst hd3
      refine ⟨?_, ?_⟩
      · rw [weylComponents_four_eq_ten]
        decide
      · exact (stable_bound_orbit_iff_spatial_dim_three (le_refl 3) hk hr₀ horbit).1.mpr rfl
  · refine ⟨weylComponents_four_eq_ten, ?_, ?_⟩
    · norm_num [effPotDeriv1]
    · norm_num [effPotDeriv2]

set_option genSizeOfSpec false in
/-- Descriptive viability data for dimension `D = d + 1` with circular orbit parameters `(L, k, r₀)`,
kept independent of any external normative selection flag `normativeMandate : Bool`. -/
structure GravityDimensionData where
  d : ℕ
  L : ℝ
  k : ℝ
  r₀ : ℝ
  k_pos : 0 < k
  r₀_pos : 0 < r₀

/-- Descriptive conditional viability law: `(0 < W(d+1) ∧ 0 < V_eff''(r₀)) ↔ d + 1 = 4`
at circular equilibria, independent of any external normative mandate parameter. -/
def GravityDimConditionalLaw (g : GravityDimensionData) (_normativeMandate : Bool) : Prop :=
  effPotDeriv1 g.d g.L g.k g.r₀ = 0 →
    (0 < weylComponents (g.d + 1) ∧ 0 < effPotDeriv2 g.d g.L g.k g.r₀ ↔ g.d + 1 = 4)

theorem gravityDimConditionalLaw_paramIndep :
    Becoming.Kernel.Modal.ParamIndep GravityDimConditionalLaw :=
  fun _ _ _ h => h

/-- **Conditional Dimension Selection Boundary (`dimension_selection_conditional_not_absolute`):**
Via `Becoming.Kernel.Modal.ParamIndep`, the `D = 3 + 1` mathematical selection theorem is
purely conditional on propagating Weyl degrees of freedom + stable Keplerian bound orbits,
and never unconditionally entails any normative mandate. -/
theorem dimension_selection_conditional_not_absolute :
    Becoming.Kernel.Modal.ParamIndep GravityDimConditionalLaw ∧
      ¬ (∀ g b, GravityDimConditionalLaw g b → b = true) := by
  let g0 : GravityDimensionData := ⟨3, 1, 1, 1, one_pos, one_pos⟩
  have hHolds : GravityDimConditionalLaw g0 true := fun horbit =>
    (spacetime_4d_unique_viable_gravity_dimension.1 3 1 1 1 one_pos one_pos horbit)
  refine ⟨gravityDimConditionalLaw_paramIndep, ?_⟩
  exact gravityDimConditionalLaw_paramIndep.cannot_entail hHolds (v₀ := false) (by decide)

end

end LorentzianContinuumEmergence
