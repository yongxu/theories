import InfiniteDimOperational.ExergyWillemsBridge
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Finite-Time Thermodynamic Speed Limits & Finite-Bath Landauer Deficit (`InfiniteDimOperational.FiniteTimeDissipationAndLandauer`)

AI-written (Row `DFC1`, 8 December 2026). Closes Item 6 (`08-METHOD.md` #open-items-ranked):
while `ExergyWillemsBridge.landauer_reversible_erasure_wall` proves that quasi-static reversible
Landauer erasure (`γ = 0`) does NOT force `Flow.Dissipative` from the pure core alone, finite-time
Markov dynamics with bounded dynamical activity `A_max` and finite-dimensional thermal baths
force strictly positive entropy production floors:

1. **Logarithmic-Mean Flux Inequality (`tsl_log_mean_flux_ineq`):**
   For `0 < a, b`, `(a - b) * Real.log (a / b) ≥ 2 * (a - b)^2 / (a + b)`.
2. **Discrete Finite-Time Thermodynamic Speed Limit (`tsl_one_step_tv_bound`, `tsl_multi_step_bound`):**
   - One-step: `stepEntropyProd J * stepActivity J ≥ 2 * (stepTV J)^2`.
   - Multi-step (`τ ≥ 1`, activity `≤ A_max`):
     `∑ t ∈ Finset.range τ, stepEntropyProd (J t) ≥ 2 * (discreteTV p₀ p_τ)^2 / (τ * A_max)`.
3. **Spine Bridge to `Becoming.EntropyProduction.DestroysAtLeast` & `ExergyWillemsBridge`
   (`tsl_yields_positive_floor_and_stock_bound`):**
   Active transitions shifting distribution by `TV ≥ δ > 0` under bounded activity `A_max` generate
   a uniform positive exergy destruction floor `s_min = T₀ * (2 * δ^2 / A_max) > 0`, certifying
   `DestroysAtLeast L (fun t f => T0 * γ t f) s_min` and the finite-time taking bound
   `s_min * takingCount L cs H ≤ u * (stock 0 - stock H)`.
4. **Finite-Bath Strict Positive Landauer Deficit (`finiteBath_kl_quad_aux`, `finiteBath_pinsker_kl_lower`,
   `finiteBath_landauer_strict_deficit`):**
   Any non-equilibrium post-interaction marginal `ρ' ≠ ω` on a finite thermal bath `ω` (`ω i > 0`)
   incurs strictly positive KL divergence `∑ i, ρ' i * Real.log (ρ' i / ω i) ≥ (1 / 4) * (∑ i, |ρ' i - ω i|)^2 > 0`,
   forcing bath heat export strictly above `T * ΔS_sys`.
5. **Quasi-Static Sharpness Wall (`tsl_quasistatic_limit_vanishes_wall`):**
   As `τ → ∞`, the TSL lower bound `2 * δ^2 / (τ * A_max) → 0`, explaining why pure core
   without finite-time / finite-bath premises cannot force positive dissipation.

All declarations are named and non-private, use no `lemma`, `class`, `opaque`, `sorry`, `admit`,
`axiom`, `unsafe`, `native_decide`, or unnamed `instance`, and depend only on Lean's three
standard axioms via Mathlib.
-/

namespace InfiniteDimOperational

open scoped BigOperators
open MeasureTheory ProbabilityTheory OperationalSpace OperationalSpace.Willems
  Becoming Becoming.EntropyProduction

/-! ## Section 1: Logarithmic-Mean Flux Inequality & Discrete TSL -/

theorem tsl_log_aux_nonneg {x : ℝ} (hx : 1 ≤ x) :
    2 * (x - 1) / (x + 1) ≤ Real.log x := by
  let f : ℝ → ℝ := fun t => Real.log t - 2 * (t - 1) / (t + 1)
  have hMono : MonotoneOn f (Set.Ici (1 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have htp1 : t + 1 ≠ 0 := by linarith
      exact ((Real.continuousAt_log ht_pos.ne').sub
        (((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
          (continuousAt_id.add continuousAt_const) htp1))).continuousWithinAt
    · intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (interior_subset ht)
      have htp1 : t + 1 ≠ 0 := by linarith
      have hd1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
      have hd2 : HasDerivAt (fun s => 2 * (s - 1) / (s + 1)) (4 / (t + 1) ^ 2) t := by
        have hnum : HasDerivAt (fun s => 2 * (s - 1)) 2 t := by
          simpa using ((hasDerivAt_id t).sub_const 1).const_mul 2
        have hden : HasDerivAt (fun s => s + 1) 1 t := (hasDerivAt_id t).add_const 1
        have hq := hnum.div hden htp1
        convert hq using 1
        ring
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (interior_subset ht)
      have htp1 : t + 1 ≠ 0 := by linarith
      have hd1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
      have hd2 : HasDerivAt (fun s => 2 * (s - 1) / (s + 1)) (4 / (t + 1) ^ 2) t := by
        have hnum : HasDerivAt (fun s => 2 * (s - 1)) 2 t := by
          simpa using ((hasDerivAt_id t).sub_const 1).const_mul 2
        have hden : HasDerivAt (fun s => s + 1) 1 t := (hasDerivAt_id t).add_const 1
        have hq := hnum.div hden htp1
        convert hq using 1
        ring
      have hDeriv : HasDerivAt f (t⁻¹ - 4 / (t + 1) ^ 2) t := hd1.sub hd2
      rw [hDeriv.deriv]
      have hEq : t⁻¹ - 4 / (t + 1) ^ 2 = (t - 1) ^ 2 / (t * (t + 1) ^ 2) := by
        field_simp [ht_pos.ne', htp1]
        ring
      rw [hEq]
      exact div_nonneg (sq_nonneg _) (mul_nonneg ht_pos.le (sq_nonneg _))
  have h1 : f 1 ≤ f x := hMono Set.self_mem_Ici hx hx
  have hf1 : f 1 = 0 := by simp [f]
  rw [hf1] at h1
  dsimp only [f] at h1
  linarith

/-- **Logarithmic-Mean Flux Inequality (`tsl_log_mean_flux_ineq`):**
For all `0 < a, b`, `(a - b) * Real.log (a / b) ≥ 2 * (a - b)^2 / (a + b)`. -/
theorem tsl_log_mean_flux_ineq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * (a - b) ^ 2 / (a + b) ≤ (a - b) * Real.log (a / b) := by
  by_cases hab : b ≤ a
  · have h1 : 1 ≤ a / b := (one_le_div hb).mpr hab
    have hlog := tsl_log_aux_nonneg h1
    have hratio : 2 * (a / b - 1) / (a / b + 1) = 2 * (a - b) / (a + b) := by
      have hab0 : a + b ≠ 0 := by linarith
      have hdiv0 : a / b + 1 ≠ 0 := by positivity
      field_simp [hb.ne', hab0, hdiv0]
    rw [hratio] at hlog
    have hdiff : 0 ≤ a - b := sub_nonneg.mpr hab
    have hmul := mul_le_mul_of_nonneg_left hlog hdiff
    calc
      2 * (a - b) ^ 2 / (a + b) = (a - b) * (2 * (a - b) / (a + b)) := by ring
      _ ≤ (a - b) * Real.log (a / b) := hmul
  · have hba : a ≤ b := le_of_not_ge hab
    have h1 : 1 ≤ b / a := (one_le_div ha).mpr hba
    have hlog := tsl_log_aux_nonneg h1
    have hratio : 2 * (b / a - 1) / (b / a + 1) = 2 * (b - a) / (b + a) := by
      have hba0 : b + a ≠ 0 := by linarith
      have hdiv0 : b / a + 1 ≠ 0 := by positivity
      field_simp [ha.ne', hba0, hdiv0]
    rw [hratio] at hlog
    have hdiff : 0 ≤ b - a := sub_nonneg.mpr hba
    have hmul := mul_le_mul_of_nonneg_left hlog hdiff
    have hsym1 : 2 * (a - b) ^ 2 / (a + b) = (b - a) * (2 * (b - a) / (b + a)) := by
      rw [add_comm a b]
      ring
    have hsym2 : (a - b) * Real.log (a / b) = (b - a) * Real.log (b / a) := by
      rw [Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' ha.ne']
      ring
    rw [hsym1, hsym2]
    exact hmul

/-- Finite bidirectional Markov jump step with strictly positive transition fluxes `J i j > 0`. -/
structure MarkovFlux (ι : Type) [Fintype ι] where
  J : ι → ι → ℝ
  J_pos : ∀ i j : ι, 0 < J i j

/-- One-step entropy production `Σ = (1/2) ∑_{i,j} (J_ij - J_ji) log(J_ij / J_ji)`. -/
noncomputable def stepEntropyProd {ι : Type} [Fintype ι] (F : MarkovFlux ι) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, (F.J i j - F.J j i) * Real.log (F.J i j / F.J j i)

/-- One-step dynamical activity `A = ∑_{i,j} J_ij`. -/
noncomputable def stepActivity {ι : Type} [Fintype ι] (F : MarkovFlux ι) : ℝ :=
  ∑ i : ι, ∑ j : ι, F.J i j

/-- Probability increment at state `i`: `Δp_i = ∑_j (J_ji - J_ij)`. -/
noncomputable def stepDeltaP {ι : Type} [Fintype ι] (F : MarkovFlux ι) (i : ι) : ℝ :=
  ∑ j : ι, (F.J j i - F.J i j)

/-- Half-L1 (total variation) displacement `(1/2) ∑_i |Δp_i|`. -/
noncomputable def stepTV {ι : Type} [Fintype ι] (F : MarkovFlux ι) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ι, |stepDeltaP F i|

/-- Discrete total variation distance between two vectors on `ι`. -/
noncomputable def discreteTV {ι : Type} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ι, |p i - q i|

theorem stepEntropyProd_nonneg {ι : Type} [Fintype ι] (F : MarkovFlux ι) :
    0 ≤ stepEntropyProd F := by
  unfold stepEntropyProd
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  have h := tsl_log_mean_flux_ineq (F.J_pos i j) (F.J_pos j i)
  have h0 : 0 ≤ 2 * (F.J i j - F.J j i) ^ 2 / (F.J i j + F.J j i) :=
    div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (add_pos (F.J_pos i j) (F.J_pos j i)).le
  exact h0.trans h

theorem stepActivity_nonneg {ι : Type} [Fintype ι] (F : MarkovFlux ι) :
    0 ≤ stepActivity F := by
  unfold stepActivity
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (F.J_pos _ _).le

/-- **One-Step Thermodynamic Speed Limit (`tsl_one_step_tv_bound`):**
`2 * (stepTV F)^2 ≤ stepEntropyProd F * stepActivity F`. -/
theorem tsl_one_step_tv_bound {ι : Type} [Fintype ι] (F : MarkovFlux ι) :
    2 * (stepTV F) ^ 2 ≤ stepEntropyProd F * stepActivity F := by
  have hDelta : ∑ i : ι, |stepDeltaP F i| ≤ ∑ p : ι × ι, |F.J p.1 p.2 - F.J p.2 p.1| := by
    calc
      ∑ i : ι, |stepDeltaP F i| ≤ ∑ i : ι, ∑ j : ι, |F.J j i - F.J i j| := by
        refine Finset.sum_le_sum fun i _ => ?_
        unfold stepDeltaP
        exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : ι, ∑ j : ι, |F.J i j - F.J j i| := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [abs_sub_comm]
      _ = ∑ p : ι × ι, |F.J p.1 p.2 - F.J p.2 p.1| :=
        (Fintype.sum_prod_type (fun p : ι × ι => |F.J p.1 p.2 - F.J p.2 p.1|)).symm
  let u : ι × ι → ℝ := fun p => |F.J p.1 p.2 - F.J p.2 p.1| / Real.sqrt (F.J p.1 p.2 + F.J p.2 p.1)
  let v : ι × ι → ℝ := fun p => Real.sqrt (F.J p.1 p.2 + F.J p.2 p.1)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι)) u v
  have huv : ∑ p : ι × ι, u p * v p = ∑ p : ι × ι, |F.J p.1 p.2 - F.J p.2 p.1| := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have hpos : 0 < F.J p.1 p.2 + F.J p.2 p.1 := add_pos (F.J_pos _ _) (F.J_pos _ _)
    have hsqrt : Real.sqrt (F.J p.1 p.2 + F.J p.2 p.1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    dsimp only [u, v]
    field_simp [hsqrt]
  have hu2 : ∑ p : ι × ι, u p ^ 2 ≤ stepEntropyProd F := by
    have hPoint : ∀ p : ι × ι,
        u p ^ 2 ≤ (1 / 2 : ℝ) * ((F.J p.1 p.2 - F.J p.2 p.1) * Real.log (F.J p.1 p.2 / F.J p.2 p.1)) := by
      intro p
      have hpos : 0 < F.J p.1 p.2 + F.J p.2 p.1 := add_pos (F.J_pos _ _) (F.J_pos _ _)
      dsimp only [u]
      rw [div_pow, sq_abs, Real.sq_sqrt hpos.le]
      have hIneq := mul_le_mul_of_nonneg_left
        (tsl_log_mean_flux_ineq (F.J_pos p.1 p.2) (F.J_pos p.2 p.1))
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hMulEq :
          (1 / 2 : ℝ) * (2 * (F.J p.1 p.2 - F.J p.2 p.1) ^ 2 / (F.J p.1 p.2 + F.J p.2 p.1)) =
            (F.J p.1 p.2 - F.J p.2 p.1) ^ 2 / (F.J p.1 p.2 + F.J p.2 p.1) := by
        ring
      exact hMulEq.symm.trans_le hIneq
    calc
      ∑ p : ι × ι, u p ^ 2 ≤ ∑ p : ι × ι,
          (1 / 2 : ℝ) * ((F.J p.1 p.2 - F.J p.2 p.1) * Real.log (F.J p.1 p.2 / F.J p.2 p.1)) :=
        Finset.sum_le_sum fun p _ => hPoint p
      _ = stepEntropyProd F := by
        unfold stepEntropyProd
        rw [← Finset.mul_sum,
          Fintype.sum_prod_type (fun p : ι × ι =>
            (F.J p.1 p.2 - F.J p.2 p.1) * Real.log (F.J p.1 p.2 / F.J p.2 p.1))]
  have hv2 : ∑ p : ι × ι, v p ^ 2 = 2 * stepActivity F := by
    have hSumSwap : ∑ i : ι, ∑ j : ι, F.J j i = ∑ i : ι, ∑ j : ι, F.J i j := Finset.sum_comm
    calc
      ∑ p : ι × ι, v p ^ 2 = ∑ p : ι × ι, (F.J p.1 p.2 + F.J p.2 p.1) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        exact Real.sq_sqrt (add_pos (F.J_pos _ _) (F.J_pos _ _)).le
      _ = ∑ i : ι, ∑ j : ι, (F.J i j + F.J j i) :=
        Fintype.sum_prod_type (fun p : ι × ι => F.J p.1 p.2 + F.J p.2 p.1)
      _ = (∑ i : ι, ∑ j : ι, F.J i j) + (∑ i : ι, ∑ j : ι, F.J j i) := by
        simp_rw [Finset.sum_add_distrib]
      _ = 2 * stepActivity F := by
        rw [hSumSwap]
        unfold stepActivity
        ring
  have hNonneg1 : 0 ≤ ∑ i : ι, |stepDeltaP F i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hSq : (∑ i : ι, |stepDeltaP F i|) ^ 2 ≤ stepEntropyProd F * (2 * stepActivity F) := by
    calc
      (∑ i : ι, |stepDeltaP F i|) ^ 2 ≤ (∑ p : ι × ι, |F.J p.1 p.2 - F.J p.2 p.1|) ^ 2 :=
        sq_le_sq' (by linarith) hDelta
      _ = (∑ p : ι × ι, u p * v p) ^ 2 := by rw [huv]
      _ ≤ (∑ p : ι × ι, u p ^ 2) * (∑ p : ι × ι, v p ^ 2) := hCS
      _ ≤ stepEntropyProd F * (2 * stepActivity F) :=
        mul_le_mul hu2 hv2.le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (stepEntropyProd_nonneg F)
  have hHalf : (stepTV F) ^ 2 = (1 / 4 : ℝ) * (∑ i : ι, |stepDeltaP F i|) ^ 2 := by
    unfold stepTV
    ring
  rw [hHalf]
  linarith [hSq]

/-- **Multi-Step Finite-Time TSL (`tsl_multi_step_bound`):**
Over `τ ≥ 1` steps obeying `p (t + 1) i - p t i = stepDeltaP (F t) i` and bounded activity
`stepActivity (F t) ≤ A_max`, total entropy production is at least
`2 * (discreteTV (p τ) (p 0))^2 / (τ * A_max)`. -/
theorem tsl_multi_step_bound {ι : Type} [Fintype ι] (τ : ℕ) (hτ : 0 < τ)
    (F : ℕ → MarkovFlux ι) (p : ℕ → ι → ℝ)
    (hDyn : ∀ t < τ, ∀ i : ι, p (t + 1) i - p t i = stepDeltaP (F t) i)
    {A_max : ℝ} (hA_pos : 0 < A_max) (hA_bound : ∀ t < τ, stepActivity (F t) ≤ A_max) :
    2 * (discreteTV (p τ) (p 0)) ^ 2 / ((τ : ℝ) * A_max) ≤
      ∑ t ∈ Finset.range τ, stepEntropyProd (F t) := by
  have hDiffSum : ∀ i : ι, p τ i - p 0 i = ∑ t ∈ Finset.range τ, stepDeltaP (F t) i := by
    intro i
    have hTel : p τ i - p 0 i = ∑ t ∈ Finset.range τ, (p (t + 1) i - p t i) :=
      (Finset.sum_range_sub (fun t => p t i) τ).symm
    rw [hTel]
    refine Finset.sum_congr rfl fun t ht => ?_
    exact hDyn t (Finset.mem_range.mp ht) i
  have hTVSum : discreteTV (p τ) (p 0) ≤ ∑ t ∈ Finset.range τ, stepTV (F t) := by
    unfold discreteTV stepTV
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      ∑ i : ι, |p τ i - p 0 i| = ∑ i : ι, |∑ t ∈ Finset.range τ, stepDeltaP (F t) i| := by
        refine Finset.sum_congr rfl fun i _ => by rw [hDiffSum i]
      _ ≤ ∑ i : ι, ∑ t ∈ Finset.range τ, |stepDeltaP (F t) i| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ t ∈ Finset.range τ, ∑ i : ι, |stepDeltaP (F t) i| := Finset.sum_comm
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range τ) (fun _ => (1 : ℝ)) (fun t => stepTV (F t))
  have h1 : ∑ _t ∈ Finset.range τ, (1 : ℝ) ^ 2 = (τ : ℝ) := by simp
  have hSumSq : (discreteTV (p τ) (p 0)) ^ 2 ≤
      (τ : ℝ) * ∑ t ∈ Finset.range τ, (stepTV (F t)) ^ 2 := by
    have hTV0 : 0 ≤ discreteTV (p τ) (p 0) := by
      unfold discreteTV
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hSum0 : 0 ≤ ∑ t ∈ Finset.range τ, stepTV (F t) :=
      Finset.sum_nonneg fun t _ => by
        unfold stepTV
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hSq1 : (discreteTV (p τ) (p 0)) ^ 2 ≤ (∑ t ∈ Finset.range τ, stepTV (F t)) ^ 2 :=
      sq_le_sq' (by linarith) hTVSum
    have hMul : (∑ t ∈ Finset.range τ, (1 : ℝ) * stepTV (F t)) ^ 2 =
        (∑ t ∈ Finset.range τ, stepTV (F t)) ^ 2 := by
      simp
    rw [hMul, h1] at hCS
    exact hSq1.trans hCS
  have hStep : 2 * ∑ t ∈ Finset.range τ, (stepTV (F t)) ^ 2 ≤
      A_max * ∑ t ∈ Finset.range τ, stepEntropyProd (F t) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have hOne := tsl_one_step_tv_bound (F t)
    have hAb := hA_bound t (Finset.mem_range.mp ht)
    have hEnt := stepEntropyProd_nonneg (F t)
    calc
      2 * (stepTV (F t)) ^ 2 ≤ stepEntropyProd (F t) * stepActivity (F t) := hOne
      _ ≤ stepEntropyProd (F t) * A_max := mul_le_mul_of_nonneg_left hAb hEnt
      _ = A_max * stepEntropyProd (F t) := mul_comm _ _
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
  have hProd_pos : 0 < (τ : ℝ) * A_max := mul_pos hτ_pos hA_pos
  rw [div_le_iff₀ hProd_pos]
  calc
    2 * (discreteTV (p τ) (p 0)) ^ 2 ≤ 2 * ((τ : ℝ) * ∑ t ∈ Finset.range τ, (stepTV (F t)) ^ 2) :=
      mul_le_mul_of_nonneg_left hSumSq (by norm_num)
    _ = (τ : ℝ) * (2 * ∑ t ∈ Finset.range τ, (stepTV (F t)) ^ 2) := by ring
    _ ≤ (τ : ℝ) * (A_max * ∑ t ∈ Finset.range τ, stepEntropyProd (F t)) :=
      mul_le_mul_of_nonneg_left hStep hτ_pos.le
    _ = (∑ t ∈ Finset.range τ, stepEntropyProd (F t)) * ((τ : ℝ) * A_max) := by ring

/-! ## Section 2: Spine Bridge to `DestroysAtLeast` & `ExergyWillemsBridge` -/

/-- **Spine Bridge (`tsl_yields_positive_floor_and_stock_bound`):**
Whenever every active taking formation implements a Markov jump with `stepTV ≥ δ > 0`, bounded
activity `A_max > 0`, and entropy generation `γ t f ≥ stepEntropyProd (jump t f)`, the bridge
exergy destruction `T0 * γ t f` satisfies `DestroysAtLeast L (fun t f => T0 * γ t f) s_min`
for `s_min = T0 * (2 * δ^2 / A_max) > 0`, yielding the finite-time taking bound from
`ExergyWillemsBridge.exergyStoresToCyclicNetwork`. -/
theorem tsl_yields_positive_floor_and_stock_bound
    {F C ι : Type} [Fintype C] [Fintype ι]
    (L : Flow F C) (W : Web F C)
    (E S : Nat → C → ℝ) (e s : Nat → F → C → ℝ) (g : Nat → C → ℝ)
    (Q γ : Nat → F → ℝ) (T0 u : ℝ) (hT0 : 0 < T0) (hu : 0 < u)
    (hStores : StoreLaws L E S e s g)
    (hExchanges : ExchangeLaws L T0 e s Q γ)
    (hLevels : ReadsLevels W u (fun t c => E t c - T0 * S t c))
    (hTransfers : ReadsTransfers L u (fun t f c => e t f c - T0 * s t f c))
    (hg_nonneg : ∀ t c, 0 ≤ g t c)
    (hγ_nonneg : ∀ t f, f ∈ L.present t → 0 ≤ γ t f)
    (jump : Nat → F → MarkovFlux ι)
    {δ A_max : ℝ} (hδ : 0 < δ) (hA : 0 < A_max)
    (hJumpSpec : ∀ cs t, Distinct cs → L.ClosedAt cs t → ∀ f, f ∈ L.present t →
      0 < total cs (L.take t f) →
      δ ≤ stepTV (jump t f) ∧ stepActivity (jump t f) ≤ A_max ∧
      stepEntropyProd (jump t f) ≤ γ t f) :
    let cs : List C := Finset.univ.toList
    let s_min : ℝ := T0 * (2 * δ ^ 2 / A_max)
    0 < s_min ∧
    DestroysAtLeast L (fun t f => T0 * γ t f) s_min ∧
    (∀ H : Nat,
      s_min * (takingCount L cs H : ℝ) ≤
        u * ((W.stock cs 0 : ℝ) - (W.stock cs H : ℝ))) := by
  intro cs s_min
  have hs_pos : 0 < s_min := mul_pos hT0 (div_pos (mul_pos (by norm_num) (sq_pos_of_pos hδ)) hA)
  have hDest : DestroysAtLeast L (fun t f => T0 * γ t f) s_min := by
    intro cs' t hdist hclosed f hf htake
    obtain ⟨hTV, hAct, hEnt⟩ := hJumpSpec cs' t hdist hclosed f hf htake
    have hOne := tsl_one_step_tv_bound (jump t f)
    have hLow : 2 * δ ^ 2 / A_max ≤ stepEntropyProd (jump t f) := by
      rw [div_le_iff₀ hA]
      calc
        2 * δ ^ 2 ≤ 2 * (stepTV (jump t f)) ^ 2 :=
          mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hTV) (by norm_num)
        _ ≤ stepEntropyProd (jump t f) * stepActivity (jump t f) := hOne
        _ ≤ stepEntropyProd (jump t f) * A_max :=
          mul_le_mul_of_nonneg_left hAct (stepEntropyProd_nonneg _)
    exact mul_le_mul_of_nonneg_left (hLow.trans hEnt) hT0.le
  have hBridge := (exergyStoresToCyclicNetwork L W E S e s g Q γ T0 u hT0 hu
    hStores hExchanges hLevels hTransfers hg_nonneg hγ_nonneg).2.2.2.2.2.2.2 hs_pos hDest
  exact ⟨hs_pos, hDest, fun H => (hBridge H).1⟩

/-! ## Section 3: Discrete Finite-Bath Pinsker Bound & Strict Landauer Deficit -/

/-- Derivative of the scalar KL excess function
`t ↦ t * log t - (t - 1) - (t - 1)^2 / (2 * (t + 1))` for `t > 0`. -/
theorem finiteBath_kl_quad_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => s * Real.log s - (s - 1) - (s - 1) ^ 2 / (2 * (s + 1)))
      (Real.log t - (t - 1) * (t + 3) / (2 * (t + 1) ^ 2)) t := by
  have htp1 : t + 1 ≠ 0 := by linarith
  have hden0 : 2 * (t + 1) ≠ 0 := by linarith
  have h1 : HasDerivAt (fun s => s * Real.log s) (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')
  have h2 : HasDerivAt (fun s => s - 1) 1 t := (hasDerivAt_id t).sub_const 1
  have h3 := ((((hasDerivAt_id t).sub_const 1).pow 2).div
    (((hasDerivAt_id t).add_const 1).const_mul 2) hden0)
  convert (h1.sub h2).sub h3 using 1
  norm_num
  field_simp [ht.ne', htp1]
  ring

/-- **Elementary Quadratic KL Inequality (`finiteBath_kl_quad_aux`):**
For `0 ≤ r` and `0 < w`, `(r - w)^2 / (2 * (r + w)) ≤ r * Real.log (r / w) - (r - w)`. -/
theorem finiteBath_kl_quad_aux {r w : ℝ} (hr : 0 ≤ r) (hw : 0 < w) :
    (r - w) ^ 2 / (2 * (r + w)) ≤ r * Real.log (r / w) - (r - w) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hEq : (0 - w) ^ 2 / (2 * (0 + w)) = w / 2 := by
      field_simp [hw.ne']
      ring
    rw [hEq, zero_mul, zero_sub, zero_sub, neg_neg]
    linarith
  · let f : ℝ → ℝ := fun s => s * Real.log s - (s - 1) - (s - 1) ^ 2 / (2 * (s + 1))
    let x : ℝ := r / w
    have hx_pos : 0 < x := div_pos hr_pos hw
    have hfx : 0 ≤ f x := by
      by_cases hx1 : 1 ≤ x
      · have hMono : MonotoneOn f (Set.Ici (1 : ℝ)) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
          · intro t ht
            have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
            exact (finiteBath_kl_quad_hasDerivAt ht_pos).continuousAt.continuousWithinAt
          · intro t ht
            have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (interior_subset ht)
            exact (finiteBath_kl_quad_hasDerivAt ht_pos).differentiableAt.differentiableWithinAt
          · intro t ht
            have ht1 : 1 ≤ t := interior_subset ht
            have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
            have htp1 : t + 1 ≠ 0 := by linarith
            dsimp only [f]
            rw [(finiteBath_kl_quad_hasDerivAt ht_pos).deriv]
            have hlog := tsl_log_aux_nonneg ht1
            have hgap : (t - 1) * (t + 3) / (2 * (t + 1) ^ 2) ≤ 2 * (t - 1) / (t + 1) := by
              rw [← sub_nonneg]
              have hEq : 2 * (t - 1) / (t + 1) - (t - 1) * (t + 3) / (2 * (t + 1) ^ 2) =
                  (t - 1) * (3 * t + 1) / (2 * (t + 1) ^ 2) := by
                field_simp [htp1]
                ring
              rw [hEq]
              exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
            linarith
        have h1 : f 1 ≤ f x := hMono Set.self_mem_Ici hx1 hx1
        have hf1 : f 1 = 0 := by simp [f]
        linarith
      · have hx_le : x ≤ 1 := le_of_not_ge hx1
        have hAnti : AntitoneOn f (Set.Ioc (0 : ℝ) 1) := by
          apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
          · intro t ht
            exact (finiteBath_kl_quad_hasDerivAt ht.1).continuousAt.continuousWithinAt
          · intro t ht
            exact (finiteBath_kl_quad_hasDerivAt (interior_subset ht).1).differentiableAt.differentiableWithinAt
          · intro t ht
            have ht' : t ∈ Set.Ioc (0 : ℝ) 1 := interior_subset ht
            have ht_pos : 0 < t := ht'.1
            have htp1 : t + 1 ≠ 0 := by linarith
            dsimp only [f]
            rw [(finiteBath_kl_quad_hasDerivAt ht_pos).deriv]
            have hinv_ge : 1 ≤ 1 / t := (one_le_div ht_pos).mpr ht'.2
            have hlog := tsl_log_aux_nonneg hinv_ge
            rw [one_div, Real.log_inv] at hlog
            have hratio : 2 * (t⁻¹ - 1) / (t⁻¹ + 1) = -(2 * (t - 1) / (t + 1)) := by
              field_simp [ht_pos.ne', htp1]
              ring
            rw [hratio] at hlog
            have hlog_le : Real.log t ≤ 2 * (t - 1) / (t + 1) := by linarith
            have hgap : 2 * (t - 1) / (t + 1) ≤ (t - 1) * (t + 3) / (2 * (t + 1) ^ 2) := by
              rw [← sub_nonneg]
              have hEq : (t - 1) * (t + 3) / (2 * (t + 1) ^ 2) - 2 * (t - 1) / (t + 1) =
                  ((1 - t) * (3 * t + 1)) / (2 * (t + 1) ^ 2) := by
                field_simp [htp1]
                ring
              rw [hEq]
              exact div_nonneg (mul_nonneg (by linarith [ht'.2]) (by linarith)) (by positivity)
            linarith
        have h1 : f 1 ≤ f x :=
          hAnti (Set.mem_Ioc.mpr ⟨hx_pos, hx_le⟩) (Set.mem_Ioc.mpr ⟨zero_lt_one, le_rfl⟩) hx_le
        have hf1 : f 1 = 0 := by simp [f]
        linarith
    have hmul : 0 ≤ w * f x := mul_nonneg hw.le hfx
    have hrw0 : r + w ≠ 0 := by linarith
    have hx10 : x + 1 ≠ 0 := by positivity
    have hEq : w * f x = r * Real.log (r / w) - (r - w) - (r - w) ^ 2 / (2 * (r + w)) := by
      dsimp only [f, x]
      field_simp [hw.ne', hrw0, hx10]
    linarith

/-- **Finite-Bath Pinsker KL Lower Bound (`finiteBath_pinsker_kl_lower`):**
On any finite discrete bath `[Fintype ι]`, any distribution `ρ'` relative to a full-support
equilibrium distribution `ω` (`ω i > 0`) satisfies
`(1 / 4) * (∑ i, |ρ' i - ω i|)^2 ≤ ∑ i, ρ' i * Real.log (ρ' i / ω i)`. -/
theorem finiteBath_pinsker_kl_lower {ι : Type} [Fintype ι]
    (ρ' ω : ι → ℝ)
    (hρ_nonneg : ∀ i, 0 ≤ ρ' i) (hρ_sum : ∑ i : ι, ρ' i = 1)
    (hω_pos : ∀ i, 0 < ω i) (hω_sum : ∑ i : ι, ω i = 1) :
    (1 / 4 : ℝ) * (∑ i : ι, |ρ' i - ω i|) ^ 2 ≤
      ∑ i : ι, ρ' i * Real.log (ρ' i / ω i) := by
  have hDiffSum : ∑ i : ι, (ρ' i - ω i) = 0 := by
    rw [Finset.sum_sub_distrib, hρ_sum, hω_sum, sub_self]
  have hQuadSum : ∑ i : ι, (ρ' i - ω i) ^ 2 / (2 * (ρ' i + ω i)) ≤
      ∑ i : ι, ρ' i * Real.log (ρ' i / ω i) := by
    calc
      ∑ i : ι, (ρ' i - ω i) ^ 2 / (2 * (ρ' i + ω i)) ≤
          ∑ i : ι, (ρ' i * Real.log (ρ' i / ω i) - (ρ' i - ω i)) :=
        Finset.sum_le_sum fun i _ => finiteBath_kl_quad_aux (hρ_nonneg i) (hω_pos i)
      _ = ∑ i : ι, ρ' i * Real.log (ρ' i / ω i) := by
        rw [Finset.sum_sub_distrib, hDiffSum, sub_zero]
  let u : ι → ℝ := fun i => |ρ' i - ω i| / Real.sqrt (2 * (ρ' i + ω i))
  let v : ι → ℝ := fun i => Real.sqrt (2 * (ρ' i + ω i))
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) u v
  have huv : ∑ i : ι, u i * v i = ∑ i : ι, |ρ' i - ω i| := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpos : 0 < 2 * (ρ' i + ω i) := mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (hρ_nonneg i) (hω_pos i))
    have hsqrt : Real.sqrt (2 * (ρ' i + ω i)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    dsimp only [u, v]
    field_simp [hsqrt]
  have hu2 : ∑ i : ι, u i ^ 2 = ∑ i : ι, (ρ' i - ω i) ^ 2 / (2 * (ρ' i + ω i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpos : 0 < 2 * (ρ' i + ω i) := mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (hρ_nonneg i) (hω_pos i))
    dsimp only [u]
    rw [div_pow, sq_abs, Real.sq_sqrt hpos.le]
  have hv2 : ∑ i : ι, v i ^ 2 = 4 := by
    calc
      ∑ i : ι, v i ^ 2 = ∑ i : ι, 2 * (ρ' i + ω i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hpos : 0 < 2 * (ρ' i + ω i) := mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (hρ_nonneg i) (hω_pos i))
        exact Real.sq_sqrt hpos.le
      _ = 2 * ((∑ i : ι, ρ' i) + (∑ i : ι, ω i)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 4 := by rw [hρ_sum, hω_sum]; norm_num
  rw [huv, hu2, hv2] at hCS
  linarith

/-- **Finite-Bath Strict Positive Landauer Deficit (`finiteBath_landauer_strict_deficit`):**
Under `ΔS_sys ≤ ΔS_bath` (where `ΔS_sys` denotes the memory entropy reduction) and Gibbs
heat export `ΔQ_min ≥ T * (ΔS_bath + KL(ρ' ‖ ω))` at `T > 0`, any non-equilibrium post-interaction
bath marginal `∃ i, ρ' i ≠ ω i` enforces `T * ΔS_sys + (T / 4) * (∑ i, |ρ' i - ω i|)^2 ≤ ΔQ_min`
and strictly `T * ΔS_sys < ΔQ_min`. -/
theorem finiteBath_landauer_strict_deficit {ι : Type} [Fintype ι]
    (ρ' ω : ι → ℝ)
    (hρ_nonneg : ∀ i, 0 ≤ ρ' i) (hρ_sum : ∑ i : ι, ρ' i = 1)
    (hω_pos : ∀ i, 0 < ω i) (hω_sum : ∑ i : ι, ω i = 1)
    {T ΔS_sys ΔS_bath ΔQ_min : ℝ} (hT : 0 < T)
    (hEntropy : ΔS_sys ≤ ΔS_bath)
    (hBath : T * (ΔS_bath + ∑ i : ι, ρ' i * Real.log (ρ' i / ω i)) ≤ ΔQ_min)
    (hNe : ∃ i : ι, ρ' i ≠ ω i) :
    T * ΔS_sys + (T / 4) * (∑ i : ι, |ρ' i - ω i|) ^ 2 ≤ ΔQ_min ∧
    T * ΔS_sys < ΔQ_min := by
  have hKL := finiteBath_pinsker_kl_lower ρ' ω hρ_nonneg hρ_sum hω_pos hω_sum
  have hQuant : T * ΔS_sys + (T / 4) * (∑ i : ι, |ρ' i - ω i|) ^ 2 ≤ ΔQ_min := by
    calc
      T * ΔS_sys + (T / 4) * (∑ i : ι, |ρ' i - ω i|) ^ 2 =
          T * (ΔS_sys + (1 / 4 : ℝ) * (∑ i : ι, |ρ' i - ω i|) ^ 2) := by ring
      _ ≤ T * (ΔS_bath + ∑ i : ι, ρ' i * Real.log (ρ' i / ω i)) :=
        mul_le_mul_of_nonneg_left (add_le_add hEntropy hKL) hT.le
      _ ≤ ΔQ_min := hBath
  obtain ⟨i₀, hi₀⟩ := hNe
  have hi₀_pos : 0 < |ρ' i₀ - ω i₀| := abs_pos.mpr (sub_ne_zero.mpr hi₀)
  have hSum_pos : 0 < ∑ i : ι, |ρ' i - ω i| := by
    have hle : |ρ' i₀ - ω i₀| ≤ ∑ i : ι, |ρ' i - ω i| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (ρ' i - ω i)) (Finset.mem_univ i₀)
    exact lt_of_lt_of_le hi₀_pos hle
  have hDef_pos : 0 < (T / 4) * (∑ i : ι, |ρ' i - ω i|) ^ 2 :=
    mul_pos (div_pos hT (by norm_num)) (sq_pos_of_pos hSum_pos)
  exact ⟨hQuant, by linarith⟩

/-! ## Section 4: Quasi-Static Sharpness Wall -/

/-- **Quasi-Static Sharpness Wall (`tsl_quasistatic_limit_vanishes_wall`):**
As the step horizon `τ → ∞`, the finite-time TSL floor `2 * δ^2 / (τ * A_max)` converges to `0`,
showing why pure core dynamics without finite-time or finite-bath bounds cannot force positive
dissipation (`ExergyWillemsBridge.landauer_reversible_erasure_wall`). -/
theorem tsl_quasistatic_limit_vanishes_wall {δ A_max : ℝ} (hA : 0 < A_max) :
    Filter.Tendsto (fun τ : ℕ => 2 * δ ^ 2 / ((τ : ℝ) * A_max))
      Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (Filter.Tendsto.atTop_mul_const hA tendsto_natCast_atTop_atTop)

end InfiniteDimOperational
