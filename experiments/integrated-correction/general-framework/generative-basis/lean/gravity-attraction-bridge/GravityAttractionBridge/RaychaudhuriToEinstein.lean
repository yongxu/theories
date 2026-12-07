import GravityAttractionBridge.QuantumFocusingAndQNEC
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Deriv

/-!
# Raychaudhuri Focusing, Caustic Bound & Jacobson–Einstein Attraction Sign

Part 2 of `GravityAttractionBridge` (`CFP10b`). Establishes the continuous Raychaudhuri
focusing ODE consequences and bridges them into `InevitableLaws.HorizonThermodynamicsAndGravity`:

1. **`sqrt_area_second_deriv_raychaudhuri`:** Via Mathlib `HasDerivAt`, for `A(lam) > 0` with
   expansion `θ = A' / A` satisfying Raychaudhuri `θ' = -(1/2) θ² - σ² - R_kk`, proves
   `(√A)'' = -(1/2) * √A * (σ² + R_kk)`.
2. **`raychaudhuri_sqrt_area_concave` & `raychaudhuri_caustic_bound`:** Proves concavity (and
   strict concavity for `0 < σ² + R_kk`) of `√A`, derives the Hawking–Penrose caustic bound
   `T < 2 / |θ₀|` when `θ(0) = θ₀ < 0` and `0 ≤ σ², 0 ≤ R_kk`, and exhibits the exact
   quadratic saturation solution reaching `A = 0` at `λ_max = 2 / |θ₀|`.
3. **`qnec_focusing_fixes_einstein_attraction_sign`:** Bridges into
   `InevitableLaws.jacobson_clausius_iff_einstein_form` and
   `InevitableLaws.jacobson_bianchi_fixes_newton_constant` to derive Einstein's field equation
   with `G = horizonNewtonConstant hbar η_S = 1 / (4 * hbar * η_S) > 0` and attractive
   focusing sign fixed by DPI/QNEC.
-/

namespace GravityAttractionBridge

open scoped Matrix Topology
open InevitableLaws

noncomputable section

/-! ## Section 1: Exact Second Derivative of `√A` & Raychaudhuri Concavity -/

theorem sqrt_area_first_deriv {A θ : ℝ → ℝ} {lam : ℝ}
    (hA_pos : 0 < A lam) (hA_deriv : HasDerivAt A (θ lam * A lam) lam) :
    HasDerivAt (fun x => Real.sqrt (A x)) ((1 / 2 : ℝ) * θ lam * Real.sqrt (A lam)) lam := by
  have hsqrt := hA_deriv.sqrt hA_pos.ne'
  have hEq : (θ lam * A lam) / (2 * Real.sqrt (A lam)) = (1 / 2 : ℝ) * θ lam * Real.sqrt (A lam) := by
    have hsq : Real.sqrt (A lam) ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
    have hmul : Real.sqrt (A lam) * Real.sqrt (A lam) = A lam := Real.mul_self_sqrt hA_pos.le
    calc
      (θ lam * A lam) / (2 * Real.sqrt (A lam))
          = (θ lam * (Real.sqrt (A lam) * Real.sqrt (A lam))) / (2 * Real.sqrt (A lam)) := by rw [hmul]
      _ = (1 / 2 : ℝ) * θ lam * Real.sqrt (A lam) := by field_simp [hsq]
  simpa only [hEq] using hsqrt

/-- **Raychaudhuri `√A` Identity (`sqrt_area_second_deriv_raychaudhuri`):**
On an open domain `s` where `A(lam) > 0` and `A'(lam) = θ(lam) A(lam)`, if at `lam0 ∈ s` the expansion
satisfies Raychaudhuri's equation `θ'(lam0) = -(1/2) θ(lam0)² - σSq - Rkk`, then
`(√A)'(lam) = (1/2) θ(lam) √A(lam)` on `s` and `(√A)''(lam0) = -(1/2) √A(lam0) (σSq + Rkk)`. -/
theorem sqrt_area_second_deriv_raychaudhuri
    {A θ : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) {lam0 σSq Rkk : ℝ} (hlam0 : lam0 ∈ s)
    (hA_pos : ∀ lam ∈ s, 0 < A lam)
    (hA_deriv : ∀ lam ∈ s, HasDerivAt A (θ lam * A lam) lam)
    (hθ_deriv : HasDerivAt θ (-(1 / 2 : ℝ) * (θ lam0) ^ 2 - σSq - Rkk) lam0) :
    (∀ lam ∈ s, HasDerivAt (fun x => Real.sqrt (A x)) ((1 / 2 : ℝ) * θ lam * Real.sqrt (A lam)) lam) ∧
    HasDerivAt (fun x => (1 / 2 : ℝ) * θ x * Real.sqrt (A x))
      (-(1 / 2 : ℝ) * Real.sqrt (A lam0) * (σSq + Rkk)) lam0 ∧
    HasDerivAt (deriv (fun x => Real.sqrt (A x)))
      (-(1 / 2 : ℝ) * Real.sqrt (A lam0) * (σSq + Rkk)) lam0 := by
  have hFirst : ∀ lam ∈ s,
      HasDerivAt (fun x => Real.sqrt (A x)) ((1 / 2 : ℝ) * θ lam * Real.sqrt (A lam)) lam :=
    fun lam hlam => sqrt_area_first_deriv (hA_pos lam hlam) (hA_deriv lam hlam)
  have hU_deriv := hFirst lam0 hlam0
  have hHalf_theta :
      HasDerivAt (fun x => (1 / 2 : ℝ) * θ x)
        ((1 / 2 : ℝ) * (-(1 / 2 : ℝ) * (θ lam0) ^ 2 - σSq - Rkk)) lam0 :=
    hθ_deriv.const_mul (1 / 2 : ℝ)
  have hProd := hHalf_theta.mul hU_deriv
  have hVal :
      (1 / 2 : ℝ) * (-(1 / 2 : ℝ) * (θ lam0) ^ 2 - σSq - Rkk) * Real.sqrt (A lam0) +
        (1 / 2 : ℝ) * θ lam0 * ((1 / 2 : ℝ) * θ lam0 * Real.sqrt (A lam0)) =
      -(1 / 2 : ℝ) * Real.sqrt (A lam0) * (σSq + Rkk) := by
    ring
  have hSecond :
      HasDerivAt (fun x => (1 / 2 : ℝ) * θ x * Real.sqrt (A x))
        (-(1 / 2 : ℝ) * Real.sqrt (A lam0) * (σSq + Rkk)) lam0 := by
    simpa only [hVal] using hProd
  have hEqOn : Set.EqOn (deriv (fun x => Real.sqrt (A x)))
      (fun x => (1 / 2 : ℝ) * θ x * Real.sqrt (A x)) s :=
    fun x hx => (hFirst x hx).deriv
  have hNH : s ∈ 𝓝 lam0 := hs.mem_nhds hlam0
  have hSecondDeriv :
      HasDerivAt (deriv (fun x => Real.sqrt (A x)))
        (-(1 / 2 : ℝ) * Real.sqrt (A lam0) * (σSq + Rkk)) lam0 :=
    hSecond.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hNH hEqOn)
  exact ⟨hFirst, hSecond, hSecondDeriv⟩

/-- **Concavity of `√A` under Non-Negative Shear & Curvature (`raychaudhuri_sqrt_area_concave`):**
When `A(lam) > 0`, `θ' = -(1/2) θ² - σSq - Rkk`, `0 ≤ σSq`, and `0 ≤ Rkk` on `(a, b)`,
`√A` is concave on `[a, b]`, and strictly concave whenever `0 < σSq + Rkk` on `(a, b)`. -/
theorem raychaudhuri_sqrt_area_concave
    {A θ σSq Rkk : ℝ → ℝ} {a b : ℝ}
    (hA_pos : ∀ lam ∈ Set.Ioo a b, 0 < A lam)
    (hA_cont : ContinuousOn A (Set.Icc a b))
    (hA_deriv : ∀ lam ∈ Set.Ioo a b, HasDerivAt A (θ lam * A lam) lam)
    (hθ_deriv : ∀ lam ∈ Set.Ioo a b,
      HasDerivAt θ (-(1 / 2 : ℝ) * (θ lam) ^ 2 - σSq lam - Rkk lam) lam)
    (hσ : ∀ lam ∈ Set.Ioo a b, 0 ≤ σSq lam)
    (hR : ∀ lam ∈ Set.Ioo a b, 0 ≤ Rkk lam) :
    ConcaveOn ℝ (Set.Icc a b) (fun lam => Real.sqrt (A lam)) ∧
    ((∀ lam ∈ Set.Ioo a b, 0 < σSq lam + Rkk lam) →
      StrictConcaveOn ℝ (Set.Icc a b) (fun lam => Real.sqrt (A lam))) := by
  have hInt : interior (Set.Icc a b) = Set.Ioo a b := interior_Icc
  have hCont : ContinuousOn (fun lam => Real.sqrt (A lam)) (Set.Icc a b) := hA_cont.sqrt
  have hFirst : ∀ lam ∈ Set.Ioo a b,
      HasDerivWithinAt (fun x => Real.sqrt (A x))
        ((1 / 2 : ℝ) * θ lam * Real.sqrt (A lam)) (Set.Ioo a b) lam := by
    intro lam hlam
    exact (sqrt_area_second_deriv_raychaudhuri isOpen_Ioo hlam hA_pos hA_deriv
      (hθ_deriv lam hlam)).1 lam hlam |>.hasDerivWithinAt
  have hSecond : ∀ lam ∈ Set.Ioo a b,
      HasDerivWithinAt (fun x => (1 / 2 : ℝ) * θ x * Real.sqrt (A x))
        (-(1 / 2 : ℝ) * Real.sqrt (A lam) * (σSq lam + Rkk lam)) (Set.Ioo a b) lam := by
    intro lam hlam
    exact (sqrt_area_second_deriv_raychaudhuri isOpen_Ioo hlam hA_pos hA_deriv
      (hθ_deriv lam hlam)).2.1.hasDerivWithinAt
  have hConc : ConcaveOn ℝ (Set.Icc a b) (fun lam => Real.sqrt (A lam)) := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos
      (f' := fun lam => (1 / 2 : ℝ) * θ lam * Real.sqrt (A lam))
      (f'' := fun lam => -(1 / 2 : ℝ) * Real.sqrt (A lam) * (σSq lam + Rkk lam))
      (convex_Icc a b) hCont ?_ ?_ ?_
    · simpa only [hInt] using hFirst
    · simpa only [hInt] using hSecond
    · intro lam hlam
      rw [hInt] at hlam
      have hu : 0 ≤ Real.sqrt (A lam) := Real.sqrt_nonneg _
      have hsr : 0 ≤ σSq lam + Rkk lam := add_nonneg (hσ lam hlam) (hR lam hlam)
      nlinarith
  refine ⟨hConc, fun hStrict => ?_⟩
  refine strictConcaveOn_of_deriv2_neg (convex_Icc a b) hCont ?_
  intro lam hlam
  rw [hInt] at hlam
  have hD := (sqrt_area_second_deriv_raychaudhuri isOpen_Ioo hlam hA_pos hA_deriv
    (hθ_deriv lam hlam)).2.2
  have hEqD2 : deriv^[2] (fun x => Real.sqrt (A x)) lam =
      -(1 / 2 : ℝ) * Real.sqrt (A lam) * (σSq lam + Rkk lam) := by
    change deriv (deriv (fun x => Real.sqrt (A x))) lam = _
    exact hD.deriv
  rw [hEqD2]
  have hu : 0 < Real.sqrt (A lam) := Real.sqrt_pos.mpr (hA_pos lam hlam)
  have hsr : 0 < σSq lam + Rkk lam := hStrict lam hlam
  nlinarith

/-! ## Section 2: Hawking–Penrose Caustic Bound & Exact Saturation -/

/-- **Raychaudhuri Caustic Bound (`raychaudhuri_caustic_bound`):**
If a positive-area null congruence on `[0, T]` (`T > 0`) starts converging (`θ(0) = θ₀ < 0`)
and satisfies `θ'(lam) ≤ -(1/2) θ(lam)²` (`σ² ≥ 0, R_kk ≥ 0`), then:
1. `√A(lam) ≤ √A(0) * (1 + (1/2) * θ₀ * lam)` for all `lam ∈ [0, T]`, and
2. `T < 2 / |θ₀|` (no positive-area congruence survives to or past `λ_max = 2 / |θ₀|`). -/
theorem raychaudhuri_caustic_bound
    {A θ σSq Rkk : ℝ → ℝ} {T θ₀ : ℝ} (hT : 0 < T)
    (hθ₀ : θ 0 = θ₀) (hθ₀_neg : θ₀ < 0)
    (hA_pos : ∀ lam ∈ Set.Icc 0 T, 0 < A lam)
    (hA_deriv : ∀ lam ∈ Set.Icc 0 T, HasDerivAt A (θ lam * A lam) lam)
    (hθ_deriv : ∀ lam ∈ Set.Icc 0 T,
      HasDerivAt θ (-(1 / 2 : ℝ) * (θ lam) ^ 2 - σSq lam - Rkk lam) lam)
    (hσ : ∀ lam ∈ Set.Icc 0 T, 0 ≤ σSq lam)
    (hR : ∀ lam ∈ Set.Icc 0 T, 0 ≤ Rkk lam) :
    (∀ lam ∈ Set.Icc 0 T, Real.sqrt (A lam) ≤ Real.sqrt (A 0) * (1 + (1 / 2 : ℝ) * θ₀ * lam)) ∧
    T < 2 / |θ₀| := by
  let u : ℝ → ℝ := fun lam => Real.sqrt (A lam)
  let u' : ℝ → ℝ := fun lam => (1 / 2 : ℝ) * θ lam * u lam
  have hu_deriv : ∀ lam ∈ Set.Icc 0 T, HasDerivAt u (u' lam) lam :=
    fun lam hlam => sqrt_area_first_deriv (hA_pos lam hlam) (hA_deriv lam hlam)
  have hu'_deriv : ∀ lam ∈ Set.Icc 0 T,
      HasDerivAt u' (-(1 / 2 : ℝ) * u lam * (σSq lam + Rkk lam)) lam := by
    intro lam hlam
    have hHalf : HasDerivAt (fun x => (1 / 2 : ℝ) * θ x)
        ((1 / 2 : ℝ) * (-(1 / 2 : ℝ) * (θ lam) ^ 2 - σSq lam - Rkk lam)) lam :=
      (hθ_deriv lam hlam).const_mul (1 / 2 : ℝ)
    have hProd := hHalf.mul (hu_deriv lam hlam)
    have hVal :
        (1 / 2 : ℝ) * (-(1 / 2 : ℝ) * (θ lam) ^ 2 - σSq lam - Rkk lam) * u lam +
          (1 / 2 : ℝ) * θ lam * u' lam =
        -(1 / 2 : ℝ) * u lam * (σSq lam + Rkk lam) := by
      dsimp [u']
      ring
    simpa only [u', hVal] using hProd
  have hu'_cont : ContinuousOn u' (Set.Icc 0 T) :=
    fun lam hlam => (hu'_deriv lam hlam).continuousAt.continuousWithinAt
  have hu'_diff : DifferentiableOn ℝ u' (interior (Set.Icc 0 T)) :=
    fun lam hlam => (hu'_deriv lam (interior_subset hlam)).differentiableAt.differentiableWithinAt
  have hu'_anti : AntitoneOn u' (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hu'_cont hu'_diff ?_
    intro lam hlam
    have hmem : lam ∈ Set.Icc 0 T := interior_subset hlam
    rw [(hu'_deriv lam hmem).deriv]
    have hu_nn : 0 ≤ u lam := Real.sqrt_nonneg _
    have hsr : 0 ≤ σSq lam + Rkk lam := add_nonneg (hσ lam hmem) (hR lam hmem)
    nlinarith
  have hu'_bound : ∀ lam ∈ interior (Set.Icc 0 T), deriv u lam ≤ (1 / 2 : ℝ) * θ₀ * u 0 := by
    intro lam hlam
    have hmem : lam ∈ Set.Icc 0 T := interior_subset hlam
    rw [(hu_deriv lam hmem).deriv]
    have h0mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
    have hle := hu'_anti h0mem hmem hmem.1
    simpa only [u', hθ₀] using hle
  have hu_cont : ContinuousOn u (Set.Icc 0 T) :=
    fun lam hlam => (hu_deriv lam hlam).continuousAt.continuousWithinAt
  have hu_diff : DifferentiableOn ℝ u (interior (Set.Icc 0 T)) :=
    fun lam hlam => (hu_deriv lam (interior_subset hlam)).differentiableAt.differentiableWithinAt
  have hBound : ∀ lam ∈ Set.Icc 0 T,
      u lam ≤ u 0 * (1 + (1 / 2 : ℝ) * θ₀ * lam) := by
    intro lam hlam
    have hMVT := (convex_Icc 0 T).image_sub_le_mul_sub_of_deriv_le hu_cont hu_diff hu'_bound
      0 ⟨le_rfl, hT.le⟩ lam hlam hlam.1
    linarith
  refine ⟨hBound, ?_⟩
  have hT_bound := hBound T ⟨hT.le, le_rfl⟩
  have hAT_pos : 0 < u T := Real.sqrt_pos.mpr (hA_pos T ⟨hT.le, le_rfl⟩)
  have hA0_pos : 0 < u 0 := Real.sqrt_pos.mpr (hA_pos 0 ⟨le_rfl, hT.le⟩)
  have hLin : 0 < 1 + (1 / 2 : ℝ) * θ₀ * T := by
    nlinarith
  have hAbs : |θ₀| = -θ₀ := abs_of_neg hθ₀_neg
  rw [hAbs, lt_div_iff₀ (neg_pos.mpr hθ₀_neg)]
  linarith

/-- Exact saturation congruence `A_sat(lam) = A₀ (1 + (θ₀ / 2) lam)²`, `θ_sat(lam) = θ₀ / (1 + (θ₀ / 2) lam)`:
satisfies `A_sat'(lam) = θ_sat(lam) A_sat(lam)` and `θ_sat'(lam) = -(1/2) θ_sat(lam)²` for `lam < 2 / |θ₀|`,
reaching a caustic `A_sat(2 / |θ₀|) = 0` at `λ_max = 2 / |θ₀|`. -/
def causticSaturationArea (A₀ θ₀ lam : ℝ) : ℝ :=
  A₀ * (1 + (θ₀ / 2) * lam) ^ 2

def causticSaturationTheta (θ₀ lam : ℝ) : ℝ :=
  θ₀ / (1 + (θ₀ / 2) * lam)

theorem raychaudhuri_caustic_saturation
    {A₀ θ₀ lam : ℝ} (hθ₀_neg : θ₀ < 0) (hlam : lam < 2 / |θ₀|) :
    let factor := 1 + (θ₀ / 2) * lam
    factor ≠ 0 ∧
      HasDerivAt (causticSaturationArea A₀ θ₀)
        (causticSaturationTheta θ₀ lam * causticSaturationArea A₀ θ₀ lam) lam ∧
      HasDerivAt (causticSaturationTheta θ₀)
        (-(1 / 2 : ℝ) * (causticSaturationTheta θ₀ lam) ^ 2) lam ∧
      causticSaturationArea A₀ θ₀ (2 / |θ₀|) = 0 := by
  have hAbs : |θ₀| = -θ₀ := abs_of_neg hθ₀_neg
  have hFac_pos : 0 < 1 + (θ₀ / 2) * lam := by
    rw [hAbs, lt_div_iff₀ (neg_pos.mpr hθ₀_neg)] at hlam
    linarith
  have hFac_ne : 1 + (θ₀ / 2) * lam ≠ 0 := hFac_pos.ne'
  have hLin : HasDerivAt (fun x => 1 + (θ₀ / 2) * x) (θ₀ / 2) lam := by
    simpa only [zero_add, mul_one] using
      ((hasDerivAt_id lam).const_mul (θ₀ / 2)).const_add 1
  have hAreaDeriv :
      HasDerivAt (causticSaturationArea A₀ θ₀)
        (causticSaturationTheta θ₀ lam * causticSaturationArea A₀ θ₀ lam) lam := by
    have hPow := (hLin.pow 2).const_mul A₀
    have hEq :
        A₀ * (↑2 * (1 + (θ₀ / 2) * lam) ^ (2 - 1) * (θ₀ / 2)) =
          causticSaturationTheta θ₀ lam * causticSaturationArea A₀ θ₀ lam := by
      unfold causticSaturationTheta causticSaturationArea
      field_simp [hFac_ne]
      ring
    exact (hPow.congr_deriv hEq : _)
  have hThetaDeriv :
      HasDerivAt (causticSaturationTheta θ₀)
        (-(1 / 2 : ℝ) * (causticSaturationTheta θ₀ lam) ^ 2) lam := by
    have hInv := hLin.inv hFac_ne
    have hDiv := hInv.const_mul θ₀
    have hEq :
        θ₀ * (-(θ₀ / 2) / (1 + (θ₀ / 2) * lam) ^ 2) =
          -(1 / 2 : ℝ) * (causticSaturationTheta θ₀ lam) ^ 2 := by
      unfold causticSaturationTheta
      field_simp [hFac_ne]
    have hDiv' : HasDerivAt (causticSaturationTheta θ₀)
        (θ₀ * (-(θ₀ / 2) / (1 + (θ₀ / 2) * lam) ^ 2)) lam := by
      simpa only [causticSaturationTheta, div_eq_mul_inv] using hDiv
    exact hDiv'.congr_deriv hEq
  have hZero : causticSaturationArea A₀ θ₀ (2 / |θ₀|) = 0 := by
    unfold causticSaturationArea
    rw [hAbs]
    have hCancel : 1 + (θ₀ / 2) * (2 / -θ₀) = 0 := by
      field_simp [hθ₀_neg.ne]
      ring
    rw [hCancel]
    ring
  exact ⟨hFac_ne, hAreaDeriv, hThetaDeriv, hZero⟩

/-! ## Section 3: Bridge to Jacobson–Einstein Equation & Positive Attraction Sign -/

/-- **QNEC + Raychaudhuri Focusing Fix Einstein's Attraction Sign
(`qnec_focusing_fixes_einstein_attraction_sign`):**
Combines `InevitableLaws.jacobson_clausius_iff_einstein_form` and
`InevitableLaws.jacobson_bianchi_fixes_newton_constant` with QNEC + DPI (`0 ≤ S_out_dd`):
1. Local Clausius heat-entropy balance and Bianchi conservation yield Einstein's equation
   `einsteinTensor R_ric + Λ • minkowskiEta = (8 * π * G) • T_stress` with
   `G = horizonNewtonConstant hbar η_S = 1 / (4 * hbar * η_S) > 0`.
2. Along any null generator `k` (`IsNullVector k`), `k ⬝ᵥ (R_ric *ᵥ k) = 8 * π * G * (k ⬝ᵥ (T_stress *ᵥ k))`.
3. Under QNEC and DPI (`0 ≤ S_out_dd`), `0 ≤ k ⬝ᵥ (R_ric *ᵥ k)` (`R_kk ≥ 0`), fixing the
   attractive focusing sign `(√A)'' ≤ 0` via `sqrt_area_second_deriv_raychaudhuri`. -/
theorem qnec_focusing_fixes_einstein_attraction_sign
    (R_ric T_stress : SpacetimeTensor)
    (hR : R_ricᵀ = R_ric) (hT : T_stressᵀ = T_stress)
    {hbar κ η_S Λ : ℝ} (hhbar : 0 < hbar) (hκ : 0 < κ) (hη : 0 < η_S)
    (hClausius : ∀ k, IsNullVector k →
      deltaQ T_stress k = T_unruh hbar κ * deltaS η_S κ R_ric k)
    (k : Fin 4 → ℝ) (hk : IsNullVector k)
    {A_cross S_out_dd : ℝ} (hA_cross : 0 < A_cross)
    (hQNEC : (hbar / (2 * Real.pi * A_cross)) * S_out_dd ≤ deltaQ T_stress k)
    (hDPI : 0 ≤ S_out_dd) :
    let G := horizonNewtonConstant hbar η_S
    0 < G ∧
    (∃ f : ℝ, f = -(1 / 2) * minkowskiTrace R_ric + Λ →
      einsteinTensor R_ric + Λ • minkowskiEta = (8 * Real.pi * G) • T_stress) ∧
    k ⬝ᵥ (R_ric *ᵥ k) = (8 * Real.pi * G) * deltaQ T_stress k ∧
    0 ≤ k ⬝ᵥ (R_ric *ᵥ k) ∧
    (∀ {A θ : ℝ → ℝ} {s : Set ℝ}, IsOpen s → ∀ {lam0 σSq : ℝ}, lam0 ∈ s →
      (∀ lam ∈ s, 0 < A lam) →
      (∀ lam ∈ s, HasDerivAt A (θ lam * A lam) lam) →
      HasDerivAt θ (-(1 / 2 : ℝ) * (θ lam0) ^ 2 - σSq - k ⬝ᵥ (R_ric *ᵥ k)) lam0 →
      0 ≤ σSq →
      deriv (deriv (fun x => Real.sqrt (A x))) lam0 ≤ 0) := by
  have hG : 0 < horizonNewtonConstant hbar η_S := by
    unfold horizonNewtonConstant
    positivity
  obtain ⟨f₀, hf₀⟩ :=
    (jacobson_clausius_iff_einstein_form R_ric T_stress hR hT hhbar hκ hη).mp hClausius
  have hEin_cond : ∃ f : ℝ, f = -(1 / 2) * minkowskiTrace R_ric + Λ →
      einsteinTensor R_ric + Λ • minkowskiEta =
        (8 * Real.pi * horizonNewtonConstant hbar η_S) • T_stress :=
    ⟨f₀, fun hcons => jacobson_bianchi_fixes_newton_constant R_ric T_stress hbar η_S f₀ Λ hf₀ hcons⟩
  have hNullProj : k ⬝ᵥ (R_ric *ᵥ k) =
      (8 * Real.pi * horizonNewtonConstant hbar η_S) * deltaQ T_stress k := by
    have hcoeff : 8 * Real.pi * horizonNewtonConstant hbar η_S =
        2 * Real.pi / (hbar * η_S) := by
      unfold horizonNewtonConstant
      field_simp [hhbar.ne', hη.ne', Real.pi_ne_zero]
      ring
    have hdot := congrArg (fun M : SpacetimeTensor => k ⬝ᵥ (M *ᵥ k)) hf₀
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul] at hdot
    have hEta0 : k ⬝ᵥ (minkowskiEta *ᵥ k) = 0 := hk
    rw [hEta0, mul_zero, add_zero] at hdot
    rw [hcoeff, hdot]
    rfl
  have hFocus := dpi_qnec_forces_null_focusing hhbar hη hA_cross hNullProj hQNEC hDPI
  refine ⟨hG, hEin_cond, hNullProj, hFocus.2.1, ?_⟩
  intro A θ s hs lam0 σSq hlam0 hA_pos hA_deriv hθ_deriv hσ
  have hD2 := (sqrt_area_second_deriv_raychaudhuri hs hlam0 hA_pos hA_deriv hθ_deriv).2.2
  rw [hD2.deriv]
  have hu : 0 ≤ Real.sqrt (A lam0) := Real.sqrt_nonneg _
  have hRkk : 0 ≤ k ⬝ᵥ (R_ric *ᵥ k) := hFocus.2.1
  nlinarith

end

end GravityAttractionBridge
