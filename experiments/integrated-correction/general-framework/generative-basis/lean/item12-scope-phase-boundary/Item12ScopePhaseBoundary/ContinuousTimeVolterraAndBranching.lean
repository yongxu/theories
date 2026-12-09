import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence

/-!
# Continuous-Time Volterra Integral Echoes & Stochastic Galton–Watson Branching Dynamics
(`Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching`)

Row `IT12` (`L2` Mathlib Std-3 module: `{propext, Classical.choice, Quot.sound}`).
Formalizes over `ℝ`:
1. **Continuous-Time Volterra Integral Echoes (`volterraReserveCont`, `powerLawKernel`,
   `powerLaw_matched_balance_collapse_wall`, `expKernelCont_tail_echo_le`,
   `minSafeWindowCont_iff_tailBound_le`, `expKernelCont_safe_truncation_restored`,
   `cont_nonMarkovian_truncation_fiberSplit`, `powerLaw_any_window_fiberSplit`):**
   - Models continuous-time Volterra reserve
     `volterraReserveCont init s d K t = init + (∫ τ in (0 : ℝ)..t, s τ - d τ) - (∫ τ in (0 : ℝ)..t, K τ * d (t - τ))`
     via `MeasureTheory.intervalIntegral`.
   - For singular power-law kernels `K τ = c * (1 + τ) ^ (-α)` (`0 < α < 1`, `c > 0`) and sustained
     demand `d₀ ≤ d u`, derives the exact `intervalIntegral` lower bound
     `(c * d₀ / (1 - α)) * ((1 + t) ^ (1 - α) - 1)` and explicit finite collapse time
     `powerLawCollapseTime` where `volterraReserveCont < floor` even under matched instantaneous
     flow (`∀ τ, d τ ≤ s τ`).
   - For integrable exponential kernels `K τ = K₀ * Real.exp (-lam * τ)` (`lam > 0`, `K₀ ≥ 0`),
     proves the closed-form `intervalIntegral` tail bound
     `∫ τ in W..t, K τ * d (t - τ) ≤ (K₀ * dMax / lam) * Real.exp (-lam * W)`, derives the sharp
     minimum safe continuous truncation window `minSafeWindowCont`, restores boundedness for
     `W ≥ W*_cont`, and proves a continuous `Becoming.Kernel.Modal.FiberSplit` wall when heavy-tail
     remainder exceeds safety margin for any finite `W`.
2. **Stochastic Open-Carrier Galton–Watson Branching Dynamics (`expectedCarriers`, `gwVariance`,
   `subcritical_expectedCarriers_tendsto_zero`, `subcritical_gwVariance_tendsto_zero`,
   `supercritical_expectedCarriers_tendsto_atTop`, `branchingDilutionStep`,
   `supercritical_ungated_dilution_wall`, `renewalGated_share_preserves_floor`):**
   - Formalizes population expectation recurrence `expectedCarriers N₀ μ t = N₀ * μ ^ t` and
     offspring variance recurrence `gwVariance N₀ μ σSq t`, proving exponential extinction
     (`Tendsto ... atTop (nhds 0)`) for `0 ≤ μ < 1`, linear variance growth at `μ = 1`, and
     supercritical divergence (`Tendsto ... atTop atTop`) for `1 < μ`.
   - Under total substrate cap `M_total`, proves that supercritical ungated branching drives
     per-carrier expected share `M_total / expectedCarriers N₀ μ t` strictly below any viability
     floor `m_min > 0` in explicit finite steps `branchingDilutionStep`, whereas renewal-gated
     merging/capping preserves per-carrier share above `m_min` forever.
3. **Dual Boundaries (`验 ⊭`, `独 ⊭`) & Named Prop Master Witness
   (`contVolterra_finite_prefix_wall`, `contVolterraBranching_evaluative_nonentailment`,
   `ContinuousTimeVolterraBranchingMasterWitness`, `continuousTime_volterra_branching_master_witness`):**
   Reuses `Becoming.FinitePrefixFirewall` and `Becoming.Kernel.Modal.ParamIndep.cannot_entail`
   directly with zero duplicated primitives.

## Limitations & Failure Walls
- **Rule 2 Empirical Correspondence Boundary:** All theorems hold inside explicit continuous-time
  `intervalIntegral` Volterra models and real-valued branching expectation/variance recurrences;
  empirical correspondence (`K τ = c * (1 + τ) ^ (-α)`, `K τ = K₀ * Real.exp (-lam * τ)`, `μ`,
  or substrate cap `M_total`) is an empirical question outside these proofs.
- **Power-Law & Unbounded Memory Collapse Walls:** Matched instantaneous flow never prevents
  singular power-law echo collapse (`powerLaw_matched_balance_collapse_wall`), and no finite
  continuous truncation window certifies safety against heavy-tail remainder (`powerLaw_any_window_fiberSplit`).
- **Supercritical Dilution & Dual Non-Entailment Walls (`验 ⊭`, `独 ⊭`):** Ungated supercritical
  branching collapses per-carrier substrate share below `m_min` (`supercritical_ungated_dilution_wall`),
  finite passing prefixes never certify eternal viability (`contVolterra_finite_prefix_wall`), and
  safe truncation/branching laws never entail normative weighting of uncoupled zero-return channels
  (`contVolterraBranching_evaluative_nonentailment`).
-/

set_option genInjectivity false

namespace Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching

open scoped BigOperators
open Filter Topology MeasureTheory
open Becoming
open Becoming.Kernel.Modal

/-! ## Section 1: Continuous-Time Volterra Integral Echoes & Power-Law Collapse -/

/-- Continuous-time Volterra delayed echo integral `∫ τ in (0 : ℝ)..t, K τ * d (t - τ)`. -/
noncomputable def volterraEchoCont (K d : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, K τ * d (t - τ)

/-- Cumulative continuous-time instantaneous net flow `∫ τ in (0 : ℝ)..t, s τ - d τ`. -/
noncomputable def apparentNetBalanceCont (s d : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, s τ - d τ

/-- Apparent continuous-time reserve ignoring historical Volterra echo load. -/
noncomputable def apparentReserveCont (init : ℝ) (s d : ℝ → ℝ) (t : ℝ) : ℝ :=
  init + apparentNetBalanceCont s d t

/-- True continuous-time Volterra reserve accounting for delayed echo integral. -/
noncomputable def volterraReserveCont (init : ℝ) (s d K : ℝ → ℝ) (t : ℝ) : ℝ :=
  init + (∫ τ in (0 : ℝ)..t, s τ - d τ) - (∫ τ in (0 : ℝ)..t, K τ * d (t - τ))

/-- Whenever instantaneous demand never exceeds supply on `[0, t]`, `apparentReserveCont` stays
at or above `floor` (`floor ≤ init`). -/
theorem apparentReserveCont_ge_of_instBalance {init floor t : ℝ} {s d : ℝ → ℝ}
    (hInit : floor ≤ init) (ht : 0 ≤ t)
    (hInt : IntervalIntegrable (fun τ => s τ - d τ) volume 0 t)
    (hBal : ∀ τ ∈ Set.Icc 0 t, d τ ≤ s τ) :
    floor ≤ apparentReserveCont init s d t := by
  have hNet : 0 ≤ apparentNetBalanceCont s d t := by
    unfold apparentNetBalanceCont
    calc (0 : ℝ) = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero]
      _ ≤ ∫ τ in (0 : ℝ)..t, s τ - d τ :=
          intervalIntegral.integral_mono_on ht intervalIntegrable_const hInt
            fun τ hτ => sub_nonneg.mpr (hBal τ hτ)
  unfold apparentReserveCont
  linarith

/-- **Apparent Continuous-Time Balance Collapse Wall:**
Even when instantaneous flow satisfies `d τ ≤ s τ` throughout `[0, t]`, whenever accumulated
Volterra echo exceeds `apparentReserveCont init s d t - floor`, true `volterraReserveCont` drops
strictly below `floor`. -/
theorem apparent_balance_collapse_cont_of_echo_exceeds {init floor t : ℝ} {s d K : ℝ → ℝ}
    (hInit : floor ≤ init) (ht : 0 ≤ t)
    (hInt : IntervalIntegrable (fun τ => s τ - d τ) volume 0 t)
    (hBal : ∀ τ ∈ Set.Icc 0 t, d τ ≤ s τ)
    (hEcho : apparentReserveCont init s d t - floor < volterraEchoCont K d t) :
    floor ≤ apparentReserveCont init s d t ∧ volterraReserveCont init s d K t < floor := by
  refine ⟨apparentReserveCont_ge_of_instBalance hInit ht hInt hBal, ?_⟩
  unfold volterraReserveCont apparentReserveCont apparentNetBalanceCont volterraEchoCont at *
  linarith

/-- Singular power-law Volterra memory kernel `K τ = c * (1 + τ) ^ (-α)`. -/
noncomputable def powerLawKernel (c α τ : ℝ) : ℝ :=
  c * (1 + τ) ^ (-α)

theorem powerLawKernel_nonneg {c α τ : ℝ} (hc : 0 ≤ c) (hτ : 0 ≤ τ) :
    0 ≤ powerLawKernel c α τ := by
  unfold powerLawKernel
  exact mul_nonneg hc (Real.rpow_pos_of_pos (by linarith) (-α)).le

theorem powerLawSafe_continuous (c α d₀ : ℝ) :
    Continuous (fun τ : ℝ => c * (1 + max 0 τ) ^ (-α) * d₀) := by
  have hEq : (fun τ : ℝ => c * (1 + max 0 τ) ^ (-α) * d₀) =
      fun τ : ℝ => c * Real.exp (Real.log (1 + max 0 τ) * (-α)) * d₀ := by
    funext τ
    rw [Real.rpow_def_of_pos (by linarith [le_max_left (0 : ℝ) τ])]
  rw [hEq]
  refine (continuous_const.mul (Real.continuous_exp.comp ?_)).mul continuous_const
  refine (Continuous.log (continuous_const.add (continuous_const.max continuous_id)) ?_).mul
    continuous_const
  intro τ
  change 1 + max 0 τ ≠ 0
  linarith [le_max_left (0 : ℝ) τ]

theorem powerLawKernel_antitone_neg_monotoneOn {c α a b : ℝ}
    (hc : 0 ≤ c) (hα : 0 ≤ α) (ha : 0 ≤ a) (hab : a ≤ b) :
    MonotoneOn (fun τ : ℝ => -(powerLawKernel c α τ)) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  intro τ₁ hτ₁ τ₂ hτ₂ hLe
  have h1Pos : 0 < 1 + τ₁ := by linarith [ha, hτ₁.1]
  have h2Pos : 0 < 1 + τ₂ := by linarith [ha, hτ₂.1]
  have hPowLe : (1 + τ₁) ^ α ≤ (1 + τ₂) ^ α :=
    Real.rpow_le_rpow h1Pos.le (by linarith) hα
  have hPowPos : 0 < (1 + τ₁) ^ α := Real.rpow_pos_of_pos h1Pos α
  have hInvLe : ((1 + τ₂) ^ α)⁻¹ ≤ ((1 + τ₁) ^ α)⁻¹ := inv_anti₀ hPowPos hPowLe
  rw [← Real.rpow_neg h1Pos.le, ← Real.rpow_neg h2Pos.le] at hInvLe
  unfold powerLawKernel
  have hMul : c * (1 + τ₂) ^ (-α) ≤ c * (1 + τ₁) ^ (-α) :=
    mul_le_mul_of_nonneg_left hInvLe hc
  linarith

theorem powerLawKernel_intervalIntegrable {c α a b : ℝ}
    (hc : 0 ≤ c) (hα : 0 ≤ α) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (powerLawKernel c α) volume a b := by
  have hMono : MonotoneOn (fun τ : ℝ => -(powerLawKernel c α τ)) (Set.uIcc a b) :=
    powerLawKernel_antitone_neg_monotoneOn hc hα ha hab
  have hIntNeg : IntervalIntegrable (fun τ : ℝ => -(powerLawKernel c α τ)) volume a b :=
    hMono.intervalIntegrable
  have hEq : (fun τ : ℝ => (-1 : ℝ) * -(powerLawKernel c α τ)) = powerLawKernel c α := by
    funext τ
    ring
  rw [← hEq]
  exact hIntNeg.const_mul (-1)

/-- Exact `intervalIntegral` evaluation for a power-law kernel with constant demand `d₀` on `[a, b]`. -/
theorem powerLawKernel_tail_integral_eq {c α d₀ a b : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ τ in a..b, powerLawKernel c α τ * d₀ =
      (c * d₀ / (1 - α)) * ((1 + b) ^ (1 - α) - (1 + a) ^ (1 - α)) := by
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  have hCongr : ∫ τ in a..b, powerLawKernel c α τ * d₀ =
      ∫ τ in a..b, c * (1 + max 0 τ) ^ (-α) * d₀ := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_le hab] at hτ
    have hNonneg : 0 ≤ τ := le_trans ha hτ.1
    simp [powerLawKernel, max_eq_right hNonneg]
  let F : ℝ → ℝ := fun τ => (c * d₀ / (1 - α)) * (1 + τ) ^ (1 - α)
  have hDeriv : ∀ τ ∈ Set.uIcc a b,
      HasDerivAt F (c * (1 + max 0 τ) ^ (-α) * d₀) τ := by
    intro τ hτ
    rw [Set.uIcc_of_le hab] at hτ
    have hNonneg : 0 ≤ τ := le_trans ha hτ.1
    have hBasePos : 0 < 1 + τ := by linarith
    have hLin : HasDerivAt (fun x : ℝ => 1 + x) 1 τ := (hasDerivAt_id τ).const_add 1
    have hPow := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hBasePos.ne')).comp τ hLin
    have hScaled := hPow.const_mul (c * d₀ / (1 - α))
    refine hScaled.congr_deriv ?_
    rw [max_eq_right hNonneg, show (1 - α) - 1 = -α by ring]
    field_simp [h1mα.ne']
  have hInt : IntervalIntegrable (fun τ : ℝ => c * (1 + max 0 τ) ^ (-α) * d₀) volume a b :=
    (powerLawSafe_continuous c α d₀).intervalIntegrable a b
  rw [hCongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt]
  dsimp only [F]
  ring

/-- Exact `[0, t]` power-law integral evaluation `(c * d₀ / (1 - α)) * ((1 + t) ^ (1 - α) - 1)`. -/
theorem powerLawKernel_const_integral_eq {c α d₀ t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t) :
    ∫ τ in (0 : ℝ)..t, powerLawKernel c α τ * d₀ =
      (c * d₀ / (1 - α)) * ((1 + t) ^ (1 - α) - 1) := by
  have h := powerLawKernel_tail_integral_eq (c := c) (α := α) (d₀ := d₀) hα0 hα1 le_rfl ht
  rw [add_zero, Real.one_rpow] at h
  exact h

/-- **Singular Power-Law Echo Lower Bound (`powerLawKernel_echo_lower_bound`):**
Under sustained demand `d₀ ≤ d u` over `[0, t]`, the continuous-time Volterra echo under
`K τ = c * (1 + τ) ^ (-α)` grows at least as `(c * d₀ / (1 - α)) * ((1 + t) ^ (1 - α) - 1)`. -/
theorem powerLawKernel_echo_lower_bound {c α d₀ t : ℝ} {d : ℝ → ℝ}
    (hc : 0 ≤ c) (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t)
    (hDraw : ∀ u ∈ Set.Icc 0 t, d₀ ≤ d u)
    (hIntEcho : IntervalIntegrable (fun τ => powerLawKernel c α τ * d (t - τ)) volume 0 t) :
    (c * d₀ / (1 - α)) * ((1 + t) ^ (1 - α) - 1) ≤
      volterraEchoCont (powerLawKernel c α) d t := by
  have hCongr : ∫ τ in (0 : ℝ)..t, powerLawKernel c α τ * d₀ =
      ∫ τ in (0 : ℝ)..t, c * (1 + max 0 τ) ^ (-α) * d₀ := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_le ht] at hτ
    simp [powerLawKernel, max_eq_right hτ.1]
  have hIntSafe : IntervalIntegrable (fun τ : ℝ => c * (1 + max 0 τ) ^ (-α) * d₀) volume 0 t :=
    (powerLawSafe_continuous c α d₀).intervalIntegrable 0 t
  have hMono : ∫ τ in (0 : ℝ)..t, c * (1 + max 0 τ) ^ (-α) * d₀ ≤
      ∫ τ in (0 : ℝ)..t, powerLawKernel c α τ * d (t - τ) := by
    refine intervalIntegral.integral_mono_on ht hIntSafe hIntEcho fun τ hτ => ?_
    have hKnn : 0 ≤ powerLawKernel c α τ := powerLawKernel_nonneg hc hτ.1
    have hSubMem : t - τ ∈ Set.Icc 0 t := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hEq : c * (1 + max 0 τ) ^ (-α) * d₀ = powerLawKernel c α τ * d₀ := by
      simp [powerLawKernel, max_eq_right hτ.1]
    rw [hEq]
    exact mul_le_mul_of_nonneg_left (hDraw (t - τ) hSubMem) hKnn
  rw [← hCongr, powerLawKernel_const_integral_eq hα0 hα1 ht] at hMono
  exact hMono

/-- Explicit finite collapse time `T_collapse` for a singular power-law kernel `0 < α < 1`. -/
noncomputable def powerLawCollapseTime (init floor c α d₀ : ℝ) : ℝ :=
  (2 * (1 + (init - floor) * (1 - α) / (c * d₀))) ^ (1 / (1 - α))

theorem powerLawCollapseTime_pos {init floor c α d₀ : ℝ}
    (hInit : floor ≤ init) (hc : 0 < c) (hα1 : α < 1) (hd₀ : 0 < d₀) :
    0 < powerLawCollapseTime init floor c α d₀ := by
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  have hM : 1 ≤ 1 + (init - floor) * (1 - α) / (c * d₀) := by
    have hNonneg : 0 ≤ (init - floor) * (1 - α) / (c * d₀) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hInit) h1mα.le) (mul_pos hc hd₀).le
    linarith
  unfold powerLawCollapseTime
  exact Real.rpow_pos_of_pos (by linarith) _

/-- **Finite-Time Power-Law Collapse Under Matched Instantaneous Flow:**
Even when instantaneous supply matches demand (`∀ τ, s τ = d τ`, so `d τ ≤ s τ` and
`floor ≤ apparentReserveCont init s d t` for every `t ≥ 0`), sustained demand `d₀ ≤ d u` drives
`volterraReserveCont` strictly below `floor` for every `t ≥ powerLawCollapseTime init floor c α d₀`. -/
theorem powerLaw_matched_balance_collapse_at_time {init floor c α d₀ t : ℝ} {s d : ℝ → ℝ}
    (hInit : floor ≤ init) (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) (hd₀ : 0 < d₀)
    (hMatch : ∀ τ, s τ = d τ) (hDraw : ∀ u ∈ Set.Icc 0 t, d₀ ≤ d u)
    (htGe : powerLawCollapseTime init floor c α d₀ ≤ t)
    (hIntEcho : IntervalIntegrable (fun τ => powerLawKernel c α τ * d (t - τ)) volume 0 t) :
    (∀ τ, d τ ≤ s τ) ∧
    floor ≤ apparentReserveCont init s d t ∧
    volterraReserveCont init s d (powerLawKernel c α) t < floor := by
  have htPos : 0 < t := lt_of_lt_of_le (powerLawCollapseTime_pos hInit hc hα1 hd₀) htGe
  have ht : 0 ≤ t := htPos.le
  have hBal : ∀ τ, d τ ≤ s τ := fun τ => le_of_eq (hMatch τ).symm
  have hZeroFlow : (fun τ => s τ - d τ) = fun _ => 0 := by
    funext τ
    rw [hMatch τ, sub_self]
  have hIntFlow : IntervalIntegrable (fun τ => s τ - d τ) volume 0 t := by
    rw [hZeroFlow]
    exact intervalIntegrable_const
  have hNetZero : apparentNetBalanceCont s d t = 0 := by
    unfold apparentNetBalanceCont
    rw [hZeroFlow, intervalIntegral.integral_const, smul_eq_mul, mul_zero]
  have hApp : floor ≤ apparentReserveCont init s d t :=
    apparentReserveCont_ge_of_instBalance hInit ht hIntFlow (fun τ _ => hBal τ)
  let M : ℝ := 1 + (init - floor) * (1 - α) / (c * d₀)
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  have hcd : 0 < c * d₀ := mul_pos hc hd₀
  have hMGe1 : 1 ≤ M := by
    dsimp only [M]
    have hNonneg : 0 ≤ (init - floor) * (1 - α) / (c * d₀) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hInit) h1mα.le) hcd.le
    linarith
  have hPowGe : 2 * M ≤ (1 + t) ^ (1 - α) := by
    have hBaseLe : (2 * M) ^ (1 / (1 - α)) ≤ 1 + t := by
      have hCollapseEq : powerLawCollapseTime init floor c α d₀ = (2 * M) ^ (1 / (1 - α)) := rfl
      linarith
    have hRpowLe := Real.rpow_le_rpow
      (Real.rpow_pos_of_pos (by linarith : 0 < 2 * M) _).le hBaseLe h1mα.le
    rw [← Real.rpow_mul (by linarith : 0 ≤ 2 * M), one_div_mul_cancel h1mα.ne',
      Real.rpow_one] at hRpowLe
    exact hRpowLe
  have hMLt : M < (1 + t) ^ (1 - α) := by linarith
  have hEchoNeed : init - floor < (c * d₀ / (1 - α)) * ((1 + t) ^ (1 - α) - 1) := by
    have hSub : (init - floor) * (1 - α) / (c * d₀) < (1 + t) ^ (1 - α) - 1 := by
      dsimp only [M] at hMLt
      linarith
    have h1 := mul_lt_mul_of_pos_right hSub hcd
    have h2 : (init - floor) * (1 - α) < (c * d₀) * ((1 + t) ^ (1 - α) - 1) := by
      have hCancel : (init - floor) * (1 - α) / (c * d₀) * (c * d₀) = (init - floor) * (1 - α) := by
        field_simp [hcd.ne']
      linarith
    have h3 : init - floor < (c * d₀) * ((1 + t) ^ (1 - α) - 1) / (1 - α) :=
      (lt_div_iff₀ h1mα).mpr h2
    have hEq : (c * d₀) * ((1 + t) ^ (1 - α) - 1) / (1 - α) =
        (c * d₀ / (1 - α)) * ((1 + t) ^ (1 - α) - 1) := by ring
    linarith
  have hEchoGe := powerLawKernel_echo_lower_bound hc.le hα0 hα1 ht hDraw hIntEcho
  have hCollapse : volterraReserveCont init s d (powerLawKernel c α) t < floor := by
    unfold volterraReserveCont
    have hFlowInt0 : ∫ τ in (0 : ℝ)..t, s τ - d τ = 0 := hNetZero
    rw [hFlowInt0, add_zero]
    unfold volterraEchoCont at hEchoGe
    linarith
  exact ⟨hBal, hApp, hCollapse⟩

/-- **Power-Law Unbounded Echo Collapse Existence (`powerLaw_matched_balance_collapse_wall`):**
Packages the explicit finite collapse time `T_collapse = powerLawCollapseTime init floor c α d₀`
for continuous demand `d` under matched flow `s = d`. -/
theorem powerLaw_matched_balance_collapse_wall {init floor c α d₀ : ℝ} {s d : ℝ → ℝ}
    (hInit : floor ≤ init) (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) (hd₀ : 0 < d₀)
    (hMatch : ∀ τ, s τ = d τ) (hDraw : ∀ u, d₀ ≤ d u)
    (hContD : Continuous d) :
    let T_collapse := powerLawCollapseTime init floor c α d₀
    0 < T_collapse ∧
    (∀ τ, d τ ≤ s τ) ∧
    volterraReserveCont init s d (powerLawKernel c α) T_collapse < floor := by
  intro T_collapse
  have hTpos : 0 < T_collapse := powerLawCollapseTime_pos hInit hc hα1 hd₀
  have hIntK : IntervalIntegrable (powerLawKernel c α) volume 0 T_collapse :=
    powerLawKernel_intervalIntegrable hc.le hα0.le le_rfl hTpos.le
  have hContSub : Continuous (fun τ : ℝ => d (T_collapse - τ)) :=
    hContD.comp (continuous_const.sub continuous_id)
  have hComm : (fun τ : ℝ => d (T_collapse - τ) * powerLawKernel c α τ) =
      (fun τ : ℝ => powerLawKernel c α τ * d (T_collapse - τ)) := by
    funext τ
    ring
  have hIntEcho :
      IntervalIntegrable (fun τ => powerLawKernel c α τ * d (T_collapse - τ))
        volume 0 T_collapse := by
    rw [← hComm]
    exact hIntK.continuousOn_mul hContSub.continuousOn
  have hAtT := powerLaw_matched_balance_collapse_at_time hInit hc hα0 hα1 hd₀ hMatch
    (fun u _ => hDraw u) le_rfl hIntEcho
  exact ⟨hTpos, hAtT.1, hAtT.2.2⟩

/-- Concrete power-law collapse witness (`init = 10`, `floor = 5`, `c = 1`, `α = 1/2`,
`d τ = s τ = 1`). -/
theorem powerLaw_const_demand_collapse_witness :
    0 < powerLawCollapseTime 10 5 1 (1 / 2) 1 ∧
    (∀ _ : ℝ, (1 : ℝ) ≤ 1) ∧
    volterraReserveCont 10 (fun _ => 1) (fun _ => 1) (powerLawKernel 1 (1 / 2))
      (powerLawCollapseTime 10 5 1 (1 / 2) 1) < 5 :=
  powerLaw_matched_balance_collapse_wall (init := 10) (floor := 5) (c := 1) (α := 1 / 2)
    (d₀ := 1) (s := fun _ => 1) (d := fun _ => 1)
    (by norm_num) one_pos (by norm_num) (by norm_num) one_pos
    (fun _ => rfl) (fun _ => le_rfl) continuous_const

/-! ## Section 2: Exponential Kernel Safe Truncation Window `W*_cont` & Continuous `FiberSplit` -/

/-- Integrable exponentially damped Volterra kernel `K τ = K₀ * Real.exp (-lam * τ)`. -/
noncomputable def expKernelCont (K₀ lam τ : ℝ) : ℝ :=
  K₀ * Real.exp (-lam * τ)

theorem expKernelCont_nonneg {K₀ lam τ : ℝ} (hK₀ : 0 ≤ K₀) :
    0 ≤ expKernelCont K₀ lam τ :=
  mul_nonneg hK₀ (Real.exp_pos _).le

theorem expKernelCont_continuous (K₀ lam : ℝ) :
    Continuous (expKernelCont K₀ lam) :=
  continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))

/-- Exact closed-form `intervalIntegral` evaluation of the exponential tail `∫ τ in W..t, K τ * dMax`. -/
theorem expKernelCont_tail_integral_eq {K₀ lam dMax : ℝ} (hLam : 0 < lam) (W t : ℝ) :
    ∫ τ in W..t, expKernelCont K₀ lam τ * dMax =
      (K₀ * dMax / lam) * (Real.exp (-lam * W) - Real.exp (-lam * t)) := by
  let F : ℝ → ℝ := fun τ => -(K₀ * dMax / lam) * Real.exp (-lam * τ)
  have hDeriv : ∀ τ ∈ Set.uIcc W t,
      HasDerivAt F (expKernelCont K₀ lam τ * dMax) τ := by
    intro τ _
    have hMul : HasDerivAt (fun x : ℝ => -lam * x) (-lam) τ := by
      simpa using (hasDerivAt_id τ).const_mul (-lam)
    have hExp := (Real.hasDerivAt_exp (-lam * τ)).comp τ hMul
    have hScaled := hExp.const_mul (-(K₀ * dMax / lam))
    refine hScaled.congr_deriv ?_
    unfold expKernelCont
    field_simp [hLam.ne']
  have hInt : IntervalIntegrable (fun τ => expKernelCont K₀ lam τ * dMax) volume W t :=
    ((expKernelCont_continuous K₀ lam).mul continuous_const).intervalIntegrable W t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt]
  dsimp only [F]
  ring

/-- **Exponential Kernel Tail Echo Bound (`expKernelCont_tail_echo_le`):**
For `K₀ ≥ 0`, `lam > 0`, `dMax ≥ 0`, and `W ≤ t`, any integrable demand `d u ≤ dMax` satisfies
`∫ τ in W..t, K τ * d (t - τ) ≤ (K₀ * dMax / lam) * Real.exp (-lam * W)`. -/
theorem expKernelCont_tail_echo_le {K₀ lam dMax W t : ℝ} {d : ℝ → ℝ}
    (hK₀ : 0 ≤ K₀) (hLam : 0 < lam) (hdMax : 0 ≤ dMax) (hWt : W ≤ t)
    (hBound : ∀ u, d u ≤ dMax)
    (hIntEcho : IntervalIntegrable (fun τ => expKernelCont K₀ lam τ * d (t - τ)) volume W t) :
    ∫ τ in W..t, expKernelCont K₀ lam τ * d (t - τ) ≤
      (K₀ * dMax / lam) * Real.exp (-lam * W) := by
  have hIntMax : IntervalIntegrable (fun τ => expKernelCont K₀ lam τ * dMax) volume W t :=
    ((expKernelCont_continuous K₀ lam).mul continuous_const).intervalIntegrable W t
  have hMono : ∫ τ in W..t, expKernelCont K₀ lam τ * d (t - τ) ≤
      ∫ τ in W..t, expKernelCont K₀ lam τ * dMax := by
    refine intervalIntegral.integral_mono_on hWt hIntEcho hIntMax fun τ _ => ?_
    exact mul_le_mul_of_nonneg_left (hBound (t - τ)) (expKernelCont_nonneg hK₀)
  rw [expKernelCont_tail_integral_eq hLam W t] at hMono
  have hTailNonneg : 0 ≤ (K₀ * dMax / lam) * Real.exp (-lam * t) :=
    mul_nonneg (div_nonneg (mul_nonneg hK₀ hdMax) hLam.le) (Real.exp_pos _).le
  linarith

/-- Truncated continuous-time Volterra echo over `[0, min W t]`. -/
noncomputable def truncatedEchoCont (K d : ℝ → ℝ) (W t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..(min W t), K τ * d (t - τ)

/-- Discarded tail Volterra echo over `[W, t]`. -/
noncomputable def tailEchoCont (K d : ℝ → ℝ) (W t : ℝ) : ℝ :=
  ∫ τ in W..t, K τ * d (t - τ)

theorem volterraEchoCont_eq_truncated_add_tail {K d : ℝ → ℝ} {W t : ℝ} (hWt : W ≤ t)
    (hInt0 : IntervalIntegrable (fun τ => K τ * d (t - τ)) volume 0 W)
    (hInt1 : IntervalIntegrable (fun τ => K τ * d (t - τ)) volume W t) :
    volterraEchoCont K d t = truncatedEchoCont K d W t + tailEchoCont K d W t := by
  unfold volterraEchoCont truncatedEchoCont tailEchoCont
  rw [min_eq_left hWt]
  exact (intervalIntegral.integral_add_adjacent_intervals hInt0 hInt1).symm

/-- Explicit minimum safe continuous truncation window `W*_cont(margin)`. -/
noncomputable def minSafeWindowCont (K₀ lam dMax margin : ℝ) : ℝ :=
  max 0 (Real.log ((K₀ * dMax) / (lam * margin)) / lam)

theorem minSafeWindowCont_nonneg (K₀ lam dMax margin : ℝ) :
    0 ≤ minSafeWindowCont K₀ lam dMax margin :=
  le_max_left 0 _

/-- **Exact Closed-Form Continuous Safe-Window Characterization:**
For `0 < K₀`, `0 < lam`, `0 < dMax`, `0 < margin`, and `0 ≤ W`,
`minSafeWindowCont K₀ lam dMax margin ≤ W ↔ (K₀ * dMax / lam) * Real.exp (-lam * W) ≤ margin`. -/
theorem minSafeWindowCont_iff_tailBound_le {K₀ lam dMax margin W : ℝ}
    (hK₀ : 0 < K₀) (hLam : 0 < lam) (hdMax : 0 < dMax) (hMargin : 0 < margin) (hW : 0 ≤ W) :
    minSafeWindowCont K₀ lam dMax margin ≤ W ↔
      (K₀ * dMax / lam) * Real.exp (-lam * W) ≤ margin := by
  have hNumPos : 0 < K₀ * dMax := mul_pos hK₀ hdMax
  have hDenPos : 0 < lam * margin := mul_pos hLam hMargin
  have hInvPos : 0 < (lam * margin) / (K₀ * dMax) := div_pos hDenPos hNumPos
  have hLogFlip : -Real.log ((K₀ * dMax) / (lam * margin)) =
      Real.log ((lam * margin) / (K₀ * dMax)) := by
    rw [Real.log_div hNumPos.ne' hDenPos.ne', Real.log_div hDenPos.ne' hNumPos.ne']
    ring
  have hCoeffPos : 0 < K₀ * dMax / lam := div_pos hNumPos hLam
  unfold minSafeWindowCont
  rw [max_le_iff]
  constructor
  · intro ⟨_, hLogLe⟩
    have hMul : Real.log ((K₀ * dMax) / (lam * margin)) ≤ lam * W := by
      have h1 := (div_le_iff₀ hLam).mp hLogLe
      linarith
    have hNeg : -lam * W ≤ Real.log ((lam * margin) / (K₀ * dMax)) := by
      linarith [hLogFlip]
    have hExp := Real.exp_le_exp.mpr hNeg
    rw [Real.exp_log hInvPos] at hExp
    have hProd := mul_le_mul_of_nonneg_left hExp hCoeffPos.le
    have hEq : (K₀ * dMax / lam) * ((lam * margin) / (K₀ * dMax)) = margin := by
      field_simp [hLam.ne', hNumPos.ne']
    linarith
  · intro hTailLe
    refine ⟨hW, ?_⟩
    have hExpLe : Real.exp (-lam * W) ≤ (lam * margin) / (K₀ * dMax) := by
      have h1 := mul_le_mul_of_nonneg_left hTailLe (inv_pos.mpr hCoeffPos).le
      have hEq1 : (K₀ * dMax / lam)⁻¹ * ((K₀ * dMax / lam) * Real.exp (-lam * W)) =
          Real.exp (-lam * W) := by
        field_simp [hCoeffPos.ne']
      have hEq2 : (K₀ * dMax / lam)⁻¹ * margin = (lam * margin) / (K₀ * dMax) := by
        field_simp [hLam.ne', hNumPos.ne']
      linarith
    have hLog := Real.log_le_log (Real.exp_pos _) hExpLe
    rw [Real.log_exp] at hLog
    have hMul : Real.log ((K₀ * dMax) / (lam * margin)) ≤ W * lam := by
      linarith [hLogFlip]
    exact (div_le_iff₀ hLam).mpr hMul

/-- **Safe Continuous Truncation Restoration (`expKernelCont_safe_truncation_restored`):**
When `W ≥ minSafeWindowCont K₀ lam dMax margin` and the `[0, min W t]`-truncated Volterra reserve
keeps headroom `margin` above `floor`, the full continuous-time Volterra reserve stays `≥ floor`. -/
theorem expKernelCont_safe_truncation_restored
    {K₀ lam dMax margin init floor W : ℝ} {s d : ℝ → ℝ}
    (hK₀ : 0 < K₀) (hLam : 0 < lam) (hdMax : 0 < dMax) (hMargin : 0 < margin)
    (hW : 0 ≤ W) (hSafe : minSafeWindowCont K₀ lam dMax margin ≤ W)
    (hBound : ∀ u, d u ≤ dMax)
    (hIntPiece : ∀ t : ℝ, 0 ≤ t →
      IntervalIntegrable (fun τ => expKernelCont K₀ lam τ * d (t - τ)) volume 0 (min W t) ∧
      IntervalIntegrable (fun τ => expKernelCont K₀ lam τ * d (t - τ)) volume (min W t) t)
    (hTruncViable : ∀ t : ℝ, 0 ≤ t →
      floor + margin ≤ apparentReserveCont init s d t -
        truncatedEchoCont (expKernelCont K₀ lam) d W t) :
    ∀ t : ℝ, 0 ≤ t → floor ≤ volterraReserveCont init s d (expKernelCont K₀ lam) t := by
  intro t ht
  have hTailBound : (K₀ * dMax / lam) * Real.exp (-lam * W) ≤ margin :=
    (minSafeWindowCont_iff_tailBound_le hK₀ hLam hdMax hMargin hW).mp hSafe
  have hTV := hTruncViable t ht
  rcases le_or_gt W t with hWt | htW
  · have hP := hIntPiece t ht
    rw [min_eq_left hWt] at hP
    have hDecomp := volterraEchoCont_eq_truncated_add_tail hWt hP.1 hP.2
    have hTailLe := expKernelCont_tail_echo_le hK₀.le hLam hdMax.le hWt hBound hP.2
    unfold volterraReserveCont
    change floor ≤ apparentReserveCont init s d t - volterraEchoCont (expKernelCont K₀ lam) d t
    unfold tailEchoCont at hDecomp
    linarith
  · have hMinEq : min W t = t := min_eq_right htW.le
    have hEchoEq : truncatedEchoCont (expKernelCont K₀ lam) d W t =
        volterraEchoCont (expKernelCont K₀ lam) d t := by
      unfold truncatedEchoCont volterraEchoCont
      rw [hMinEq]
    rw [hEchoEq] at hTV
    unfold volterraReserveCont
    change floor ≤ apparentReserveCont init s d t - volterraEchoCont (expKernelCont K₀ lam) d t
    linarith

/-- **Strict Optimality of `W*_cont` (`expKernelCont_window_strict_optimality`):**
For any `0 ≤ W < minSafeWindowCont K₀ lam dMax margin`, the closed-form tail bound strictly exceeds
`margin`. -/
theorem expKernelCont_window_strict_optimality {K₀ lam dMax margin W : ℝ}
    (hK₀ : 0 < K₀) (hLam : 0 < lam) (hdMax : 0 < dMax) (hMargin : 0 < margin)
    (hW : 0 ≤ W) (hSmall : W < minSafeWindowCont K₀ lam dMax margin) :
    margin < (K₀ * dMax / lam) * Real.exp (-lam * W) := by
  by_contra hLe
  push Not at hLe
  have hGe := (minSafeWindowCont_iff_tailBound_le hK₀ hLam hdMax hMargin hW).mpr hLe
  linarith

/-- Concrete exponential-kernel continuous window witness (`K₀ = 1`, `lam = 1`, `dMax = 1`,
`margin = Real.exp (-1)`, `W*_cont = 1`). -/
theorem expKernelCont_safe_window_witness :
    minSafeWindowCont 1 1 1 (Real.exp (-1)) = 1 ∧
    (∀ W : ℝ, 1 ≤ W → (1 * 1 / 1) * Real.exp (-1 * W) ≤ Real.exp (-1)) ∧
    (∀ W : ℝ, 0 ≤ W → W < 1 → Real.exp (-1) < (1 * 1 / 1) * Real.exp (-1 * W)) := by
  have hEq : minSafeWindowCont 1 1 1 (Real.exp (-1)) = 1 := by
    unfold minSafeWindowCont
    have hDiv : (1 * 1 : ℝ) / (1 * Real.exp (-1)) = Real.exp 1 := by
      rw [one_mul, one_mul, one_div, Real.exp_neg, inv_inv]
    rw [hDiv, Real.log_exp, div_one]
    exact max_eq_right zero_le_one
  refine ⟨hEq, fun W hW => ?_, fun W hW0 hW1 => ?_⟩
  · have hGe : minSafeWindowCont 1 1 1 (Real.exp (-1)) ≤ W := by
      rw [hEq]
      exact hW
    exact (minSafeWindowCont_iff_tailBound_le one_pos one_pos one_pos (Real.exp_pos _)
      (by linarith)).mp hGe
  · have hLt : W < minSafeWindowCont 1 1 1 (Real.exp (-1)) := by
      rw [hEq]
      exact hW1
    exact expKernelCont_window_strict_optimality one_pos one_pos one_pos (Real.exp_pos _)
      hW0 hLt

/-- Continuous-time `W`-lag suffix projection extracting `[0, W]` history `h (t - u)`. -/
noncomputable def contWindowProj (t W : ℝ) (h : ℝ → ℝ) : ℝ → ℝ :=
  fun u => if 0 ≤ u ∧ u ≤ W then h (t - u) else 0

/-- Continuous piecewise-linear tail ramp: `0` on `[t - W, ∞)`, ramping linearly to `dTail`
over `[t - W - δ, t - W]`, and constant `dTail` on `(-∞, t - W - δ]`. -/
noncomputable def tailRampHistory (t W δ dTail : ℝ) (u : ℝ) : ℝ :=
  dTail * min 1 (max 0 (((t - W) - u) / δ))

theorem tailRampHistory_continuous (t W δ dTail : ℝ) :
    Continuous (tailRampHistory t W δ dTail) :=
  continuous_const.mul
    (continuous_const.min (continuous_const.max
      ((continuous_const.sub continuous_id).div_const δ)))

theorem tailRampHistory_nonneg {t W δ dTail : ℝ} (hdTail : 0 ≤ dTail) (u : ℝ) :
    0 ≤ tailRampHistory t W δ dTail u := by
  unfold tailRampHistory
  exact mul_nonneg hdTail (le_min zero_le_one (le_max_left _ _))

theorem contWindowProj_zero_eq_tailRamp (t W δ dTail : ℝ) (hδ : 0 < δ) :
    contWindowProj t W (fun _ => 0) = contWindowProj t W (tailRampHistory t W δ dTail) := by
  funext u
  unfold contWindowProj tailRampHistory
  split_ifs with h
  · have hLe : (t - W) - (t - u) ≤ 0 := by linarith [h.2]
    have hDivLe : ((t - W) - (t - u)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hLe hδ.le
    rw [max_eq_left hDivLe, min_eq_right zero_le_one, mul_zero]
  · rfl

/-- Viability of a continuous-time demand trajectory `h` at horizon `t`. -/
def contHistoryViable (init floor : ℝ) (s K : ℝ → ℝ) (t : ℝ) (h : ℝ → ℝ) : Prop :=
  floor ≤ volterraReserveCont init s h K t

/-- **Continuous Non-Markovian Truncation `FiberSplit` Wall:**
For any continuous window `W ≥ 0` and ramp gap `δ > 0` (`W + δ ≤ t`), if tail echo over
`[W + δ, t]` exceeds `init - floor`, then `fun _ => 0` and `tailRampHistory t W δ dTail`
agree identically on `[0, W]` (while both pass instantaneous balance under `s = tailRampHistory`),
yet strictly split `contHistoryViable`, establishing `Becoming.Kernel.Modal.FiberSplit`. -/
theorem cont_nonMarkovian_truncation_fiberSplit (K : ℝ → ℝ) {W δ t init floor dTail : ℝ}
    (hW : 0 ≤ W) (hδ : 0 < δ) (hWδt : W + δ ≤ t)
    (hInit : floor ≤ init) (hdTail : 0 ≤ dTail)
    (hKNonneg : ∀ τ ∈ Set.Icc 0 (W + δ), 0 ≤ K τ)
    (hInt0 : IntervalIntegrable (fun τ => K τ * tailRampHistory t W δ dTail (t - τ)) volume 0 (W + δ))
    (hInt1 : IntervalIntegrable (fun τ => K τ * tailRampHistory t W δ dTail (t - τ)) volume (W + δ) t)
    (hTailExceeds : init - floor < ∫ τ in (W + δ)..t, K τ * dTail) :
    Becoming.Kernel.Modal.FiberSplit
      (contWindowProj t W)
      (contHistoryViable init floor (tailRampHistory t W δ dTail) K t) := by
  let s := tailRampHistory t W δ dTail
  refine ⟨fun _ => 0, s, contWindowProj_zero_eq_tailRamp t W δ dTail hδ, ?_, ?_⟩
  · unfold contHistoryViable volterraReserveCont
    have hZeroEcho : ∫ τ in (0 : ℝ)..t, K τ * (0 : ℝ) = 0 := by
      have hFun : (fun τ => K τ * (0 : ℝ)) = fun _ => 0 := funext fun τ => mul_zero _
      rw [hFun, intervalIntegral.integral_const, smul_eq_mul, mul_zero]
    have hIntS : IntervalIntegrable (fun τ => s τ - 0) volume 0 t :=
      ((tailRampHistory_continuous t W δ dTail).sub continuous_const).intervalIntegrable 0 t
    have hNetNonneg : 0 ≤ ∫ τ in (0 : ℝ)..t, s τ - 0 := by
      calc (0 : ℝ) = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero]
        _ ≤ ∫ τ in (0 : ℝ)..t, s τ - 0 :=
            intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hIntS
              fun τ _ => by
                have hNonneg := tailRampHistory_nonneg (t := t) (W := W) (δ := δ) hdTail τ
                change 0 ≤ s τ - 0
                linarith
    rw [hZeroEcho, sub_zero]
    linarith
  · unfold contHistoryViable volterraReserveCont
    have hNetZero : ∫ τ in (0 : ℝ)..t, s τ - s τ = 0 := by
      have hFun : (fun τ => s τ - s τ) = fun _ => 0 := funext fun τ => sub_self _
      rw [hFun, intervalIntegral.integral_const, smul_eq_mul, mul_zero]
    have hSplit :
        ∫ τ in (0 : ℝ)..t, K τ * s (t - τ) =
          (∫ τ in (0 : ℝ)..(W + δ), K τ * s (t - τ)) +
          (∫ τ in (W + δ)..t, K τ * s (t - τ)) :=
      (intervalIntegral.integral_add_adjacent_intervals hInt0 hInt1).symm
    have hFirstNonneg : 0 ≤ ∫ τ in (0 : ℝ)..(W + δ), K τ * s (t - τ) := by
      calc (0 : ℝ) = ∫ _ in (0 : ℝ)..(W + δ), (0 : ℝ) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero]
        _ ≤ ∫ τ in (0 : ℝ)..(W + δ), K τ * s (t - τ) :=
            intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hInt0
              fun τ hτ => mul_nonneg (hKNonneg τ hτ) (tailRampHistory_nonneg hdTail _)
    have hSecondEq :
        ∫ τ in (W + δ)..t, K τ * s (t - τ) = ∫ τ in (W + δ)..t, K τ * dTail := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [Set.uIcc_of_le hWδt] at hτ
      have hGeOne : 1 ≤ ((t - W) - (t - τ)) / δ := by
        rw [one_le_div hδ]
        linarith [hτ.1]
      have hMax : max 0 (((t - W) - (t - τ)) / δ) = ((t - W) - (t - τ)) / δ :=
        max_eq_right (le_trans zero_le_one hGeOne)
      dsimp only [s, tailRampHistory]
      rw [hMax, min_eq_left hGeOne, mul_one]
    rw [hNetZero, add_zero, hSplit, hSecondEq]
    linarith

/-- **Continuous Finite-Window Markov Monitor Impossibility:**
Routes `cont_nonMarkovian_truncation_fiberSplit` through `Becoming.Kernel.Modal` to refute every
continuous finite-window monitor. -/
theorem cont_nonMarkovian_monitor_impossibility (K : ℝ → ℝ) {W δ t init floor dTail : ℝ}
    (hW : 0 ≤ W) (hδ : 0 < δ) (hWδt : W + δ ≤ t)
    (hInit : floor ≤ init) (hdTail : 0 ≤ dTail)
    (hKNonneg : ∀ τ ∈ Set.Icc 0 (W + δ), 0 ≤ K τ)
    (hInt0 : IntervalIntegrable (fun τ => K τ * tailRampHistory t W δ dTail (t - τ)) volume 0 (W + δ))
    (hInt1 : IntervalIntegrable (fun τ => K τ * tailRampHistory t W δ dTail (t - τ)) volume (W + δ) t)
    (hTailExceeds : init - floor < ∫ τ in (W + δ)..t, K τ * dTail) :
    ¬ Closed (fun a b => contWindowProj t W a = contWindowProj t W b)
        (contHistoryViable init floor (tailRampHistory t W δ dTail) K t) ∧
    (¬ ∃ monitor : (ℝ → ℝ) → Prop,
        ∀ h, contHistoryViable init floor (tailRampHistory t W δ dTail) K t h ↔
          monitor (contWindowProj t W h)) ∧
    (∀ cert : (ℝ → ℝ) → Prop,
      Closed (fun a b => contWindowProj t W a = contWindowProj t W b) cert →
      ¬ ((∀ h, contHistoryViable init floor (tailRampHistory t W δ dTail) K t h → cert h) ∧
         (∀ h, cert h → contHistoryViable init floor (tailRampHistory t W δ dTail) K t h))) := by
  have hSplit := cont_nonMarkovian_truncation_fiberSplit K hW hδ hWδt hInit hdTail hKNonneg
    hInt0 hInt1 hTailExceeds
  exact ⟨not_closed_of_fiberSplit hSplit,
    fiberSplit_refutes_reads_off hSplit,
    fun cert hClosed => fiberSplit_refutes_closed_cert hSplit cert hClosed⟩

/-- **Unbounded Heavy-Tail `FiberSplit` For Every Finite Continuous Window `W`:**
For the singular power-law kernel `K τ = c * (1 + τ) ^ (-α)` (`0 < α < 1`, `c > 0`) and ANY finite
continuous window `W ≥ 0`, there exists an explicit finite horizon `t > W` realizing a
`Becoming.Kernel.Modal.FiberSplit` of future viability over `contWindowProj t W`. -/
theorem powerLaw_any_window_fiberSplit {c α init floor dTail : ℝ}
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) (hInit : floor ≤ init) (hdTail : 0 < dTail)
    (W : ℝ) (hW : 0 ≤ W) :
    ∃ t : ℝ, W + 1 ≤ t ∧
      Becoming.Kernel.Modal.FiberSplit
        (contWindowProj t W)
        (contHistoryViable init floor (tailRampHistory t W 1 dTail) (powerLawKernel c α) t) := by
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  let B : ℝ := (1 + (W + 1)) ^ (1 - α) + (init - floor) * (1 - α) / (c * dTail) + 1
  have hBGe1 : 1 ≤ B := by
    have hPowGe1 : 1 ≤ (1 + (W + 1)) ^ (1 - α) :=
      Real.one_le_rpow (by linarith) h1mα.le
    have hNonneg : 0 ≤ (init - floor) * (1 - α) / (c * dTail) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hInit) h1mα.le) (mul_pos hc hdTail).le
    dsimp only [B]
    linarith
  let t : ℝ := max (W + 1) (B ^ (1 / (1 - α)))
  have hWt : W + 1 ≤ t := le_max_left _ _
  have hBLe : B ≤ (1 + t) ^ (1 - α) := by
    have hBaseLe : B ^ (1 / (1 - α)) ≤ 1 + t := by
      have hLe : B ^ (1 / (1 - α)) ≤ t := le_max_right _ _
      linarith
    have hRpowLe := Real.rpow_le_rpow
      (Real.rpow_pos_of_pos (by linarith) _).le hBaseLe h1mα.le
    rw [← Real.rpow_mul (by linarith : 0 ≤ B), one_div_mul_cancel h1mα.ne',
      Real.rpow_one] at hRpowLe
    exact hRpowLe
  have hTailExceeds : init - floor < ∫ τ in (W + 1)..t, powerLawKernel c α τ * dTail := by
    rw [powerLawKernel_tail_integral_eq hα0 hα1 (by linarith) hWt]
    have hSub : (init - floor) * (1 - α) / (c * dTail) <
        (1 + t) ^ (1 - α) - (1 + (W + 1)) ^ (1 - α) := by
      dsimp only [B] at hBLe
      linarith
    have hcd : 0 < c * dTail := mul_pos hc hdTail
    have h1 := mul_lt_mul_of_pos_right hSub hcd
    have hCancel : (init - floor) * (1 - α) / (c * dTail) * (c * dTail) =
        (init - floor) * (1 - α) := by
      field_simp [hcd.ne']
    rw [hCancel] at h1
    have h2 : init - floor < (c * dTail) * ((1 + t) ^ (1 - α) - (1 + (W + 1)) ^ (1 - α)) /
        (1 - α) := (lt_div_iff₀ h1mα).mpr (by linarith)
    have hEq : (c * dTail) * ((1 + t) ^ (1 - α) - (1 + (W + 1)) ^ (1 - α)) / (1 - α) =
        (c * dTail / (1 - α)) * ((1 + t) ^ (1 - α) - (1 + (W + 1)) ^ (1 - α)) := by ring
    linarith
  have hContRampSub : Continuous (fun τ : ℝ => tailRampHistory t W 1 dTail (t - τ)) :=
    (tailRampHistory_continuous t W 1 dTail).comp (continuous_const.sub continuous_id)
  have hComm : (fun τ : ℝ => tailRampHistory t W 1 dTail (t - τ) * powerLawKernel c α τ) =
      (fun τ : ℝ => powerLawKernel c α τ * tailRampHistory t W 1 dTail (t - τ)) := by
    funext τ
    ring
  have hInt0 :
      IntervalIntegrable (fun τ => powerLawKernel c α τ * tailRampHistory t W 1 dTail (t - τ))
        volume 0 (W + 1) := by
    rw [← hComm]
    exact (powerLawKernel_intervalIntegrable hc.le hα0.le le_rfl (by linarith)).continuousOn_mul
      hContRampSub.continuousOn
  have hInt1 :
      IntervalIntegrable (fun τ => powerLawKernel c α τ * tailRampHistory t W 1 dTail (t - τ))
        volume (W + 1) t := by
    rw [← hComm]
    exact (powerLawKernel_intervalIntegrable hc.le hα0.le (by linarith) hWt).continuousOn_mul
      hContRampSub.continuousOn
  refine ⟨t, hWt, cont_nonMarkovian_truncation_fiberSplit (powerLawKernel c α) hW one_pos hWt
    hInit hdTail.le (fun τ hτ => powerLawKernel_nonneg hc.le hτ.1) hInt0 hInt1 hTailExceeds⟩

/-! ## Section 3: Stochastic Open-Carrier Galton–Watson Branching & Split-Dilution Wall -/

/-- Galton–Watson expected carrier population `E[N_t] = N₀ * μ ^ t` on `ℝ`. -/
def expectedCarriers (N₀ μ : ℝ) (t : ℕ) : ℝ :=
  N₀ * μ ^ t

theorem expectedCarriers_zero (N₀ μ : ℝ) : expectedCarriers N₀ μ 0 = N₀ := by
  simp [expectedCarriers]

theorem expectedCarriers_succ (N₀ μ : ℝ) (t : ℕ) :
    expectedCarriers N₀ μ (t + 1) = μ * expectedCarriers N₀ μ t := by
  unfold expectedCarriers
  rw [pow_succ']
  ring

theorem expectedCarriers_pos {N₀ μ : ℝ} (hN₀ : 0 < N₀) (hμ : 0 < μ) (t : ℕ) :
    0 < expectedCarriers N₀ μ t :=
  mul_pos hN₀ (pow_pos hμ t)

/-- Bienaymé–Galton–Watson population variance recurrence `V_{t+1} = μ^2 * V_t + σ² * E[N_t]`. -/
def gwVariance (N₀ μ σSq : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => μ ^ 2 * gwVariance N₀ μ σSq t + σSq * expectedCarriers N₀ μ t

theorem gwVariance_nonneg {N₀ μ σSq : ℝ} (hN₀ : 0 ≤ N₀) (hμ : 0 ≤ μ) (hσ : 0 ≤ σSq) :
    ∀ t : ℕ, 0 ≤ gwVariance N₀ μ σSq t
  | 0 => le_rfl
  | t + 1 => by
    unfold gwVariance expectedCarriers
    exact add_nonneg (mul_nonneg (sq_nonneg μ) (gwVariance_nonneg hN₀ hμ hσ t))
      (mul_nonneg hσ (mul_nonneg hN₀ (pow_nonneg hμ t)))

/-- Exact closed-form Galton–Watson variance for non-critical multiplier `μ ≠ 1`. -/
theorem gwVariance_closed_form {N₀ μ σSq : ℝ} (hNe : μ ≠ 1) :
    ∀ t : ℕ, gwVariance N₀ μ σSq (t + 1) =
      N₀ * σSq * μ ^ t * ((1 - μ ^ (t + 1)) / (1 - μ))
  | 0 => by
    have hDen : 1 - μ ≠ 0 := sub_ne_zero.mpr hNe.symm
    unfold gwVariance expectedCarriers
    simp only [pow_zero, mul_one, zero_add, pow_one]
    have hZ : gwVariance N₀ μ σSq 0 = 0 := rfl
    rw [hZ]
    field_simp [hDen]
    ring
  | t + 1 => by
    have ih := gwVariance_closed_form (N₀ := N₀) (σSq := σSq) hNe t
    have hDen : 1 - μ ≠ 0 := sub_ne_zero.mpr hNe.symm
    change μ ^ 2 * gwVariance N₀ μ σSq (t + 1) + σSq * expectedCarriers N₀ μ (t + 1) =
      N₀ * σSq * μ ^ (t + 1) * ((1 - μ ^ (t + 2)) / (1 - μ))
    rw [ih]
    unfold expectedCarriers
    rw [pow_succ _ (t + 1), pow_succ _ t]
    field_simp [hDen]
    ring

/-- Critical branching (`μ = 1`) exhibits exact linear variance growth `t * (N₀ * σSq)`. -/
theorem critical_gwVariance_eq (N₀ σSq : ℝ) :
    ∀ t : ℕ, gwVariance N₀ 1 σSq t = (t : ℝ) * (N₀ * σSq)
  | 0 => by simp [gwVariance]
  | t + 1 => by
    have ih := critical_gwVariance_eq N₀ σSq t
    unfold gwVariance expectedCarriers
    rw [ih]
    push_cast
    simp only [one_pow, one_mul, mul_one]
    ring

/-- **Subcritical Exponential Extinction (Expectation):**
For `0 ≤ μ < 1`, `expectedCarriers N₀ μ t → 0` exponentially as `t → ∞`. -/
theorem subcritical_expectedCarriers_tendsto_zero {N₀ μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    Tendsto (expectedCarriers N₀ μ) atTop (nhds 0) := by
  simpa [expectedCarriers] using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ0 hμ1).const_mul N₀

/-- **Subcritical Exponential Extinction (Variance):**
For `0 ≤ μ < 1`, `0 ≤ N₀`, and `0 ≤ σSq`, `gwVariance N₀ μ σSq t → 0` as `t → ∞`. -/
theorem subcritical_gwVariance_tendsto_zero {N₀ μ σSq : ℝ}
    (hN₀ : 0 ≤ N₀) (hσ : 0 ≤ σSq) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    Tendsto (gwVariance N₀ μ σSq) atTop (nhds 0) := by
  have h1mμ : 0 < 1 - μ := sub_pos.mpr hμ1
  have hUpperTend : Tendsto (fun t : ℕ => (N₀ * σSq / (1 - μ)) * μ ^ t) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ0 hμ1).const_mul (N₀ * σSq / (1 - μ))
  have hShift : Tendsto (fun t : ℕ => gwVariance N₀ μ σSq (t + 1)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpperTend ?_ ?_
    · filter_upwards with t
      exact gwVariance_nonneg hN₀ hμ0 hσ (t + 1)
    · filter_upwards with t
      rw [gwVariance_closed_form hμ1.ne]
      have hFracLe : (1 - μ ^ (t + 1)) / (1 - μ) ≤ 1 / (1 - μ) :=
        div_le_div_of_nonneg_right (by linarith [pow_nonneg hμ0 (t + 1)]) h1mμ.le
      have hCoeff : 0 ≤ N₀ * σSq * μ ^ t :=
        mul_nonneg (mul_nonneg hN₀ hσ) (pow_nonneg hμ0 t)
      have hMul := mul_le_mul_of_nonneg_left hFracLe hCoeff
      have hEq : N₀ * σSq * μ ^ t * (1 / (1 - μ)) = (N₀ * σSq / (1 - μ)) * μ ^ t := by ring
      exact hMul.trans_eq hEq
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hShift

/-- **Supercritical Proliferation:**
For `0 < N₀` and `1 < μ`, `expectedCarriers N₀ μ t → ∞` as `t → ∞`. -/
theorem supercritical_expectedCarriers_tendsto_atTop {N₀ μ : ℝ} (hN₀ : 0 < N₀) (hμ1 : 1 < μ) :
    Tendsto (expectedCarriers N₀ μ) atTop atTop := by
  have hLim : Tendsto (fun t : ℕ => μ ^ t * N₀) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hμ1).atTop_mul_const hN₀
  refine hLim.congr fun t => ?_
  unfold expectedCarriers
  ring

/-- Expected substrate share per active carrier under bounded total substrate cap `M_total`. -/
noncomputable def carrierExpectedShare (M_total N₀ μ : ℝ) (t : ℕ) : ℝ :=
  M_total / expectedCarriers N₀ μ t

/-- Explicit finite dilution step `t_dilution` where supercritical ungated branching breaches
viability floor `m_min > 0`. -/
noncomputable def branchingDilutionStep (M_total N₀ m_min μ : ℝ) : ℕ :=
  Nat.floor (Real.log (M_total / (N₀ * m_min)) / Real.log μ) + 1

/-- **Supercritical Branching vs. Bounded Substrate Split-Dilution Wall:**
Under total substrate cap `M_total > 0`, if `1 < μ` and branching lacks renewal-gating, then for
EVERY positive viability floor `m_min > 0`, per-carrier expected share
`M_total / expectedCarriers N₀ μ t` drops strictly below `m_min` for all
`t ≥ branchingDilutionStep M_total N₀ m_min μ`. -/
theorem supercritical_ungated_dilution_wall {M_total N₀ m_min μ : ℝ}
    (hM : 0 < M_total) (hN₀ : 0 < N₀) (hm : 0 < m_min) (hμ1 : 1 < μ) :
    ∀ t : ℕ, branchingDilutionStep M_total N₀ m_min μ ≤ t →
      carrierExpectedShare M_total N₀ μ t < m_min := by
  intro t ht
  have hLogPos : 0 < Real.log μ := Real.log_pos hμ1
  have hNmPos : 0 < N₀ * m_min := mul_pos hN₀ hm
  have hRatioPos : 0 < M_total / (N₀ * m_min) := div_pos hM hNmPos
  have hLtFloor :
      Real.log (M_total / (N₀ * m_min)) / Real.log μ <
        (branchingDilutionStep M_total N₀ m_min μ : ℝ) := by
    unfold branchingDilutionStep
    push_cast
    exact Nat.lt_floor_add_one _
  have hStepLe : (branchingDilutionStep M_total N₀ m_min μ : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
  have hDivLt : Real.log (M_total / (N₀ * m_min)) / Real.log μ < (t : ℝ) :=
    lt_of_lt_of_le hLtFloor hStepLe
  have hMulLt : Real.log (M_total / (N₀ * m_min)) < (t : ℝ) * Real.log μ :=
    (div_lt_iff₀ hLogPos).mp hDivLt
  rw [← Real.log_pow] at hMulLt
  have hExpLt := Real.exp_lt_exp.mpr hMulLt
  have hμPos : 0 < μ := by linarith
  rw [Real.exp_log hRatioPos, Real.exp_log (pow_pos hμPos t)] at hExpLt
  have hMlt : M_total < μ ^ t * (N₀ * m_min) := (div_lt_iff₀ hNmPos).mp hExpLt
  have hDenPos : 0 < expectedCarriers N₀ μ t := expectedCarriers_pos hN₀ hμPos t
  unfold carrierExpectedShare expectedCarriers at *
  rw [div_lt_iff₀ hDenPos]
  linarith [show μ ^ t * (N₀ * m_min) = m_min * (N₀ * μ ^ t) by ring]

/-- Renewal-gated carrier count trajectory clamping supercritical proliferation at capacity
`N_cap` via carrier merging/capping. -/
def renewalGatedCarriers (N₀ μ N_cap : ℝ) : ℕ → ℝ
  | 0 => min N_cap N₀
  | t + 1 => min N_cap (μ * renewalGatedCarriers N₀ μ N_cap t)

theorem renewalGatedCarriers_pos_and_le_cap {N₀ μ N_cap : ℝ}
    (hN₀ : 0 < N₀) (hCap : 0 < N_cap) (hμ : 0 < μ) :
    ∀ t : ℕ, 0 < renewalGatedCarriers N₀ μ N_cap t ∧ renewalGatedCarriers N₀ μ N_cap t ≤ N_cap
  | 0 => ⟨lt_min hCap hN₀, min_le_left _ _⟩
  | t + 1 => by
    have ih := renewalGatedCarriers_pos_and_le_cap hN₀ hCap hμ t
    exact ⟨lt_min hCap (mul_pos hμ ih.1), min_le_left _ _⟩

/-- **Renewal-Gated Merging/Capping Preserves Per-Carrier Viability Floor:**
Whenever `N_cap * m_min ≤ M_total`, renewal-gated carrier merging/capping preserves
`m_min ≤ M_total / renewalGatedCarriers N₀ μ N_cap t` for every `t : ℕ`, even when `1 < μ`. -/
theorem renewalGated_share_preserves_floor {M_total N₀ m_min μ N_cap : ℝ}
    (hN₀ : 0 < N₀) (hCap : 0 < N_cap) (hμ : 0 < μ) (hm : 0 ≤ m_min)
    (hCapBound : N_cap * m_min ≤ M_total) :
    ∀ t : ℕ, m_min ≤ M_total / renewalGatedCarriers N₀ μ N_cap t := by
  intro t
  have hBounds := renewalGatedCarriers_pos_and_le_cap hN₀ hCap hμ t
  rw [le_div_iff₀ hBounds.1, mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_right hBounds.2 hm) hCapBound

/-- **Supercritical Dilution vs. Renewal-Gating Dichotomy:**
Under identical supercritical multiplier `1 < μ` and bounded substrate cap `M_total > 0`, ungated
branching breaches any positive viability floor `m_min > 0` by step `t_dilution`, whereas
renewal-gated merging/capping at `N_cap ≤ M_total / m_min` keeps per-carrier share `≥ m_min`
forever. -/
theorem supercritical_vs_renewalGated_dichotomy {M_total N₀ m_min μ N_cap : ℝ}
    (hM : 0 < M_total) (hN₀ : 0 < N₀) (hm : 0 < m_min) (hμ1 : 1 < μ)
    (hCap : 0 < N_cap) (hCapBound : N_cap * m_min ≤ M_total) :
    (∀ t : ℕ, branchingDilutionStep M_total N₀ m_min μ ≤ t →
      carrierExpectedShare M_total N₀ μ t < m_min) ∧
    (∀ t : ℕ, m_min ≤ M_total / renewalGatedCarriers N₀ μ N_cap t) :=
  ⟨supercritical_ungated_dilution_wall hM hN₀ hm hμ1,
    renewalGated_share_preserves_floor hN₀ hCap (by linarith) hm.le hCapBound⟩

/-! ## Section 4: Dual Boundaries (`验 ⊭`, `独 ⊭`) & Named Prop Master Witness -/

/-- Continuous-time prefix projection of a `(supply, demand)` trajectory over `(-∞, T]`. -/
noncomputable def contTracePrefix (T : ℝ) (tr : ℝ → ℝ × ℝ) : ℝ → ℝ × ℝ :=
  fun t => if t ≤ T then tr t else (0, 0)

/-- Eternal continuous-time Volterra viability requiring instantaneous balance and
`floor ≤ volterraReserveCont` for all `t ≥ 0`. -/
def eternalVolterraContViable (init floor : ℝ) (K : ℝ → ℝ) (tr : ℝ → ℝ × ℝ) : Prop :=
  (∀ t, (tr t).2 ≤ (tr t).1) ∧
  ∀ t, 0 ≤ t → floor ≤ volterraReserveCont init (fun u => (tr u).1) (fun u => (tr u).2) K t

/-- Eternally viable zero-demand continuous trace `(0, 0)`. -/
def steadyZeroContTrace : ℝ → ℝ × ℝ :=
  fun _ => (0, 0)

/-- Continuous post-horizon ramp matching `0` on `(-∞, T]` and saturating at `1` for `t ≥ T + 1`. -/
def postHorizonContRamp (T t : ℝ) : ℝ :=
  max 0 (min 1 (t - T))

/-- Post-horizon collapse trace agreeing identically with `steadyZeroContTrace` on `(-∞, T]`
and satisfying instantaneous balance `d t = s t` everywhere, yet collapsing under power-law
Volterra echo at `t₁ = max 0 T + 4`. -/
def postHorizonContCollapseTrace (T : ℝ) : ℝ → ℝ × ℝ :=
  fun t => (postHorizonContRamp T t, postHorizonContRamp T t)

theorem contTracePrefix_agree_before (T : ℝ) :
    contTracePrefix T steadyZeroContTrace =
      contTracePrefix T (postHorizonContCollapseTrace T) := by
  funext t
  unfold contTracePrefix steadyZeroContTrace postHorizonContCollapseTrace postHorizonContRamp
  split_ifs with ht
  · have hLe : t - T ≤ 0 := sub_nonpos.mpr ht
    have hMin : min 1 (t - T) ≤ 0 := le_trans (min_le_right _ _) hLe
    rw [max_eq_left hMin]
  · rfl

/-- **`验 ⊭` (`contVolterra_finite_prefix_wall`):**
Finite continuous prefixes over `(-∞, T]` of instantaneously balanced Volterra trajectories never
certify eternal continuous-time Volterra viability (`Becoming.FinitePrefixFirewall`). -/
theorem contVolterra_finite_prefix_wall (T : ℝ) :
    (∀ refutes : (ℝ → ℝ × ℝ) → Bool,
      (∀ tr, eternalVolterraContViable 1 1 (powerLawKernel 1 (1 / 2)) tr →
        refutes (contTracePrefix T tr) = false) →
      refutes (contTracePrefix T (postHorizonContCollapseTrace T)) = false) ∧
    (∀ cert : (ℝ → ℝ × ℝ) → Prop,
      Closed (fun a b => contTracePrefix T a = contTracePrefix T b) cert →
      ¬ ((∀ tr, eternalVolterraContViable 1 1 (powerLawKernel 1 (1 / 2)) tr → cert tr) ∧
         (∀ tr, cert tr → eternalVolterraContViable 1 1 (powerLawKernel 1 (1 / 2)) tr))) := by
  have hAgree := contTracePrefix_agree_before T
  have hYes : eternalVolterraContViable 1 1 (powerLawKernel 1 (1 / 2)) steadyZeroContTrace := by
    refine ⟨fun _ => le_rfl, fun t _ => ?_⟩
    unfold volterraReserveCont steadyZeroContTrace
    have hZ0 : (fun τ : ℝ => (0 : ℝ) - 0) = fun _ => 0 := funext fun _ => sub_zero 0
    have hZ1 : (fun τ : ℝ => powerLawKernel 1 (1 / 2) τ * (0 : ℝ)) = fun _ => 0 :=
      funext fun _ => mul_zero _
    rw [hZ0, hZ1]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero]
    linarith
  have hNo : ¬ eternalVolterraContViable 1 1 (powerLawKernel 1 (1 / 2))
      (postHorizonContCollapseTrace T) := by
    intro ⟨_, hAll⟩
    let t₁ : ℝ := max 0 T + 4
    have ht₁Nonneg : 0 ≤ t₁ := by dsimp only [t₁]; linarith [le_max_left (0 : ℝ) T]
    have hAtT₁ := hAll t₁ ht₁Nonneg
    have hNetZero : ∫ τ in (0 : ℝ)..t₁,
        (postHorizonContCollapseTrace T τ).1 - (postHorizonContCollapseTrace T τ).2 = 0 := by
      have hFun : (fun τ => (postHorizonContCollapseTrace T τ).1 -
          (postHorizonContCollapseTrace T τ).2) = fun _ => 0 := by
        funext τ
        unfold postHorizonContCollapseTrace
        ring
      rw [hFun, intervalIntegral.integral_const, smul_eq_mul, mul_zero]
    have hContRamp : Continuous (fun τ : ℝ => postHorizonContRamp T (t₁ - τ)) :=
      (continuous_const.max (continuous_const.min
        ((continuous_const.sub continuous_id).sub continuous_const)))
    have hComm : (fun τ : ℝ => postHorizonContRamp T (t₁ - τ) * powerLawKernel 1 (1 / 2) τ) =
        (fun τ : ℝ => powerLawKernel 1 (1 / 2) τ * postHorizonContRamp T (t₁ - τ)) := by
      funext τ
      ring
    have h3LeT₁ : (3 : ℝ) ≤ t₁ := by dsimp only [t₁]; linarith [le_max_left (0 : ℝ) T]
    have hInt03 : IntervalIntegrable
        (fun τ => powerLawKernel 1 (1 / 2) τ * postHorizonContRamp T (t₁ - τ)) volume 0 3 := by
      rw [← hComm]
      exact (powerLawKernel_intervalIntegrable zero_le_one (by norm_num) le_rfl
        (by norm_num : (0 : ℝ) ≤ 3)).continuousOn_mul hContRamp.continuousOn
    have hInt3T₁ : IntervalIntegrable
        (fun τ => powerLawKernel 1 (1 / 2) τ * postHorizonContRamp T (t₁ - τ)) volume 3 t₁ := by
      rw [← hComm]
      exact (powerLawKernel_intervalIntegrable zero_le_one (by norm_num)
        (by norm_num : (0 : ℝ) ≤ 3) h3LeT₁).continuousOn_mul hContRamp.continuousOn
    have hSplit :
        ∫ τ in (0 : ℝ)..t₁, powerLawKernel 1 (1 / 2) τ * postHorizonContRamp T (t₁ - τ) =
          (∫ τ in (0 : ℝ)..(3 : ℝ), powerLawKernel 1 (1 / 2) τ * postHorizonContRamp T (t₁ - τ)) +
          (∫ τ in (3 : ℝ)..t₁, powerLawKernel 1 (1 / 2) τ * postHorizonContRamp T (t₁ - τ)) :=
      (intervalIntegral.integral_add_adjacent_intervals hInt03 hInt3T₁).symm
    have hPart1 :
        ∫ τ in (0 : ℝ)..(3 : ℝ), powerLawKernel 1 (1 / 2) τ * postHorizonContRamp T (t₁ - τ) = 2 := by
      have hCongr :
          ∫ τ in (0 : ℝ)..(3 : ℝ), powerLawKernel 1 (1 / 2) τ * postHorizonContRamp T (t₁ - τ) =
            ∫ τ in (0 : ℝ)..(3 : ℝ), powerLawKernel 1 (1 / 2) τ * (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun τ hτ => ?_
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)] at hτ
        have hGe1 : 1 ≤ (t₁ - τ) - T := by
          dsimp only [t₁]
          linarith [hτ.2, le_max_right (0 : ℝ) T]
        unfold postHorizonContRamp
        rw [min_eq_left hGe1, max_eq_right zero_le_one]
      rw [hCongr, powerLawKernel_const_integral_eq (by norm_num) (by norm_num) (by norm_num)]
      have hSqrt4 : (1 + (3 : ℝ)) ^ (1 - (1 / 2 : ℝ)) = 2 := by
        rw [show (1 + (3 : ℝ)) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [hSqrt4]
      norm_num
    have hPart2Nonneg :
        0 ≤ ∫ τ in (3 : ℝ)..t₁, powerLawKernel 1 (1 / 2) τ * postHorizonContRamp T (t₁ - τ) := by
      have hZero : (0 : ℝ) = ∫ _ in (3 : ℝ)..t₁, (0 : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero]
      rw [hZero]
      refine intervalIntegral.integral_mono_on h3LeT₁ intervalIntegrable_const hInt3T₁
        fun τ hτ => mul_nonneg (powerLawKernel_nonneg zero_le_one (by linarith [hτ.1]))
          (le_max_left 0 _)
    unfold volterraReserveCont postHorizonContCollapseTrace at hAtT₁
    dsimp only at hAtT₁
    have hNetZero' : ∫ τ in (0 : ℝ)..t₁,
        postHorizonContRamp T τ - postHorizonContRamp T τ = 0 := hNetZero
    rw [hNetZero', add_zero, hSplit, hPart1] at hAtT₁
    linarith
  refine ⟨fun refutes hSound =>
      FinitePrefixFirewall.sound_prefix_monitor_passes_bad
        (fun _ => contTracePrefix T) 0 hAgree hYes refutes hSound,
    fun cert hClosed =>
      (FinitePrefixFirewall.agree_refutes_exact_classifier
        (Agree := fun a b => contTracePrefix T a = contTracePrefix T b)
        hAgree hYes hNo cert hClosed).2.2⟩

/-- Dynamical configuration joining continuous-time exponential Volterra safe truncation and
renewal-gated Galton–Watson branching substrate invariance. -/
structure ContVolterraBranchingDyn where
  K₀ : ℝ
  lam : ℝ
  dMax : ℝ
  margin : ℝ
  window : ℝ
  M_total : ℝ
  N₀ : ℝ
  μ : ℝ
  N_cap : ℝ
  m_min : ℝ
  K₀_pos : 0 < K₀
  lam_pos : 0 < lam
  dMax_pos : 0 < dMax
  margin_pos : 0 < margin
  window_nonneg : 0 ≤ window
  M_pos : 0 < M_total
  N₀_pos : 0 < N₀
  μ_pos : 0 < μ
  N_cap_pos : 0 < N_cap
  m_min_pos : 0 < m_min

/-- Viability law requiring safe continuous truncation `minSafeWindowCont ≤ window` and
renewal-gated substrate sufficiency `N_cap * m_min ≤ M_total`; completely independent of
whether an uncoupled zero-return outsider channel is weighted (`care : Bool`). -/
def contVolterraBranchingLaw (d : ContVolterraBranchingDyn) (_ : Bool) : Prop :=
  minSafeWindowCont d.K₀ d.lam d.dMax d.margin ≤ d.window ∧ d.N_cap * d.m_min ≤ d.M_total

noncomputable def canonicalContVolterraBranchingDyn : ContVolterraBranchingDyn where
  K₀ := 1
  lam := 1
  dMax := 1
  margin := Real.exp (-1)
  window := 1
  M_total := 10
  N₀ := 1
  μ := 2
  N_cap := 10
  m_min := 1
  K₀_pos := one_pos
  lam_pos := one_pos
  dMax_pos := one_pos
  margin_pos := Real.exp_pos (-1)
  window_nonneg := zero_le_one
  M_pos := by norm_num
  N₀_pos := one_pos
  μ_pos := by norm_num
  N_cap_pos := by norm_num
  m_min_pos := one_pos

/-- **`独 ⊭` (`contVolterraBranching_evaluative_nonentailment`):**
Safe continuous-time Volterra truncation + renewal-gated Galton–Watson viability is
`Becoming.Kernel.Modal.ParamIndep` of evaluative weighting (`care : Bool`) on an uncoupled
zero-return channel `d_out = 0`, leaves `volterraReserveCont` invariant, and by
`ParamIndep.cannot_entail` never entails `care = true`. -/
theorem contVolterraBranching_evaluative_nonentailment :
    ParamIndep contVolterraBranchingLaw ∧
    (∀ care : Bool,
      contVolterraBranchingLaw canonicalContVolterraBranchingDyn care ∧
      ∀ (init : ℝ) (s d dOut K : ℝ → ℝ) (t : ℝ),
        (∀ u, dOut u = 0) →
        volterraReserveCont init s (fun u => d u + (if care then dOut u else 0)) K t =
          volterraReserveCont init s d K t) ∧
    ¬ (∀ d' care, contVolterraBranchingLaw d' care → care = true) := by
  have hInd : ParamIndep contVolterraBranchingLaw := fun _ _ _ h => h
  have hHolds : contVolterraBranchingLaw canonicalContVolterraBranchingDyn false := by
    refine ⟨?_, ?_⟩
    · exact expKernelCont_safe_window_witness.1.le
    · simp [canonicalContVolterraBranchingDyn]
  have hBoth : ∀ care : Bool,
      contVolterraBranchingLaw canonicalContVolterraBranchingDyn care ∧
      ∀ (init : ℝ) (s d dOut K : ℝ → ℝ) (t : ℝ),
        (∀ u, dOut u = 0) →
        volterraReserveCont init s (fun u => d u + (if care then dOut u else 0)) K t =
          volterraReserveCont init s d K t := by
    intro care
    refine ⟨hInd canonicalContVolterraBranchingDyn false care hHolds, fun init s d dOut K t hdOut => ?_⟩
    have hEqD : (fun u => d u + (if care then dOut u else 0)) = d := by
      funext u
      cases care <;> simp [hdOut u]
    rw [hEqD]
  have hNoEnt : ¬ (∀ d' care, contVolterraBranchingLaw d' care → care = true) :=
    ParamIndep.cannot_entail (law := contVolterraBranchingLaw) hInd
      (d := canonicalContVolterraBranchingDyn) (v := false) hHolds (v₀ := false) Bool.noConfusion
  exact ⟨hInd, hBoth, hNoEnt⟩

/-- Named Prop master witness bundling continuous-time Volterra integral echoes, exponential
safe window `W*_cont`, non-Markovian `FiberSplit`, Galton–Watson branching & dilution walls,
`验 ⊭`, and `独 ⊭` (`Gate 3b`). -/
structure ContinuousTimeVolterraBranchingMasterWitness : Prop where
  power_law_matched_balance_collapse :
    0 < powerLawCollapseTime 10 5 1 (1 / 2) 1 ∧
    volterraReserveCont 10 (fun _ => 1) (fun _ => 1) (powerLawKernel 1 (1 / 2))
      (powerLawCollapseTime 10 5 1 (1 / 2) 1) < 5
  exp_kernel_safe_window_exact :
    minSafeWindowCont 1 1 1 (Real.exp (-1)) = 1 ∧
    (∀ W : ℝ, 1 ≤ W → (1 * 1 / 1) * Real.exp (-1 * W) ≤ Real.exp (-1)) ∧
    (∀ W : ℝ, 0 ≤ W → W < 1 → Real.exp (-1) < (1 * 1 / 1) * Real.exp (-1 * W))
  cont_nonMarkovian_fiber_split :
    ∀ W : ℝ, 0 ≤ W → ∃ t : ℝ, W + 1 ≤ t ∧
      FiberSplit (contWindowProj t W)
        (contHistoryViable 10 5 (tailRampHistory t W 1 1) (powerLawKernel 1 (1 / 2)) t)
  branching_subcritical_vs_dilution :
    Tendsto (expectedCarriers 1 (1 / 2)) atTop (nhds 0) ∧
    (∀ t : ℕ, branchingDilutionStep 10 1 1 2 ≤ t →
      carrierExpectedShare 10 1 2 t < 1) ∧
    (∀ t : ℕ, 1 ≤ 10 / renewalGatedCarriers 1 2 10 t)
  prefix_noncertification :
    ∀ T : ℝ, ∀ cert : (ℝ → ℝ × ℝ) → Prop,
      Closed (fun a b => contTracePrefix T a = contTracePrefix T b) cert →
      ¬ ((∀ tr, eternalVolterraContViable 1 1 (powerLawKernel 1 (1 / 2)) tr → cert tr) ∧
         (∀ tr, cert tr → eternalVolterraContViable 1 1 (powerLawKernel 1 (1 / 2)) tr))
  evaluative_nonentailment :
    ParamIndep contVolterraBranchingLaw ∧
    contVolterraBranchingLaw canonicalContVolterraBranchingDyn false ∧
    ¬ (∀ d' care, contVolterraBranchingLaw d' care → care = true)

/-- Master witness theorem unifying continuous-time Volterra power-law collapse, exponential
safe truncation `W*_cont`, continuous `FiberSplit`, Galton–Watson extinction vs. supercritical
split-dilution vs. renewal gating, `验 ⊭`, and `独 ⊭`. -/
theorem continuousTime_volterra_branching_master_witness :
    ContinuousTimeVolterraBranchingMasterWitness where
  power_law_matched_balance_collapse :=
    ⟨powerLaw_const_demand_collapse_witness.1, powerLaw_const_demand_collapse_witness.2.2⟩
  exp_kernel_safe_window_exact := expKernelCont_safe_window_witness
  cont_nonMarkovian_fiber_split := fun W hW =>
    powerLaw_any_window_fiberSplit (c := 1) (α := 1 / 2) (init := 10) (floor := 5) (dTail := 1)
      one_pos (by norm_num) (by norm_num) (by norm_num) one_pos W hW
  branching_subcritical_vs_dilution :=
    ⟨subcritical_expectedCarriers_tendsto_zero (by norm_num) (by norm_num),
      (supercritical_vs_renewalGated_dichotomy (M_total := 10) (N₀ := 1) (m_min := 1)
        (μ := 2) (N_cap := 10) (by norm_num) one_pos one_pos (by norm_num)
        (by norm_num) (by norm_num)).1,
      (supercritical_vs_renewalGated_dichotomy (M_total := 10) (N₀ := 1) (m_min := 1)
        (μ := 2) (N_cap := 10) (by norm_num) one_pos one_pos (by norm_num)
        (by norm_num) (by norm_num)).2⟩
  prefix_noncertification := fun T => (contVolterra_finite_prefix_wall T).2
  evaluative_nonentailment :=
    ⟨contVolterraBranching_evaluative_nonentailment.1,
      (contVolterraBranching_evaluative_nonentailment.2.1 false).1,
      contVolterraBranching_evaluative_nonentailment.2.2⟩

end Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching
