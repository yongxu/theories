import StructuralRecurrenceDynamics.ReservePhaseTransition
import ProbabilityCore.DonskerVaradhan
import GenerativeViability.ContinuousFEPBridge

/-!
# StructuralRecurrenceDynamics.RiskSensitiveRecurrence — Donsker–Varadhan Risk-Sensitive Margins & Tail Collapse (`L2`, Mathlib)

AI-written (Row `SR3-L2`, 7 December 2026). Quantitative risk-sensitive companion joining
`StructuralRecurrenceDynamics.ReservePhaseTransition` (`realReserveComp`) onto
`ProbabilityCore.DonskerVaradhan` (`riskSensitiveValue`, `dv_gap_eq_kl`, `tendsto_riskSensitiveValue_zero_right`,
`tendsto_riskSensitiveValue_atTop`) and `GenerativeViability.ContinuousFEPBridge`
(`dv_atTop_min_act_recovers_totalBurden`):

1. **Monotone Risk-Sensitive Margin Chain (`riskSensitive_margin_chain`):**
   - `E_π[ℓ] ≤ Λ_{θ₁}(ℓ) ≤ Λ_{θ₂}(ℓ) ≤ S.sup' hNe ℓ` for `0 < θ₁ ≤ θ₂`.
2. **KL-Shifted Drawdown Bound (`kl_shifted_drawdown_bound`):**
   - Directly via `ProbabilityCore.DonskerVaradhan.dv_gap_eq_kl`: for every simplex distribution `q`
     on `S`, `E_q[ℓ] ≤ Λ_θ(ℓ) + (1 / θ) * ProbabilityCore.klDiv S q π`.
3. **Regime Split Between Safe Mean and Tail Collapse (`theta_regime_split_mean_safe_tail_collapse` &
   `theta_regime_split_bool_witness`):**
   - Whenever `E_π[ℓ] < 0 < S.sup' hNe ℓ`, low-`θ` summaries (`θ → 0⁺`) report `Λ_θ(ℓ) < 0` while
     high-`θ` readouts (`θ → +∞`) detect `0 < Λ_θ(ℓ)`.
   - Concrete `Bool` witness (`ℓ false = -1`, `ℓ true = 1/2`, `π = 1/2`) proves `E_π[ℓ] = -1/4 < 0`,
     `sup' = 1/2 > 0`, `Λ_{1/2}(ℓ) < 0`, and `0 < Λ_2(ℓ)`.
4. **Worst-Case Endpoint Recovery of `L1` `totalBurden` (`riskSensitive_atTop_recovers_l1_totalBurden`):**
   - Joins `GenerativeViability.dv_atTop_min_act_recovers_totalBurden` to `realReserveComp` floor
     preservation.

Not proved and outside this module (Rule 2 limitations): empirical calibration of priors `π` or
loss observables `ℓ` on real agents; finite-prefix certification of eternal safety (`验 ⊭`); or
normative selection of risk sensitivity `θ` from dynamics (`独 ⊭`).
-/

namespace StructuralRecurrenceDynamics

open ProbabilityCore
open ProbabilityCore.DonskerVaradhan

/-- **Risk-Sensitive Margin Chain (`riskSensitive_margin_chain`):**
For any full-support prior `π` on a nonempty finite set `S` and `0 < θ₁ ≤ θ₂`, the risk-sensitive
value interpolates monotonically from the prior expectation to the worst-case supremum:
`E_π[ℓ] ≤ Λ_{θ₁}(ℓ) ≤ Λ_{θ₂}(ℓ) ≤ S.sup' hNe ℓ`. -/
theorem riskSensitive_margin_chain {U : Type*} (S : Finset U) (hNe : S.Nonempty)
    (π ℓ : U → ℝ) (hπ : IsFullSupportPrior S π) {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 < θ₁) (hle : θ₁ ≤ θ₂) :
    (∑ u ∈ S, π u * ℓ u) ≤ riskSensitiveValue S π ℓ θ₁ ∧
    riskSensitiveValue S π ℓ θ₁ ≤ riskSensitiveValue S π ℓ θ₂ ∧
    riskSensitiveValue S π ℓ θ₂ ≤ S.sup' hNe ℓ := by
  have hθ₂ : 0 < θ₂ := lt_of_lt_of_le hθ₁ hle
  refine ⟨expected_le_riskSensitiveValue S π ℓ hπ hθ₁,
    riskSensitiveValue_mono_theta S π ℓ hπ hθ₁ hle,
    riskSensitiveValue_le_sup S hNe π ℓ hπ hθ₂⟩

/-- **KL-Shifted Drawdown Bound (`kl_shifted_drawdown_bound`):**
Directly from the exact Donsker–Varadhan gap identity `dv_gap_eq_kl`, every simplex distribution
`q` on `S` satisfies `E_q[ℓ] ≤ Λ_θ(ℓ) + (1 / θ) * klDiv S q π` for all `θ > 0`. -/
theorem kl_shifted_drawdown_bound {U : Type*} (S : Finset U) (π ℓ q : U → ℝ) {θ : ℝ}
    (hπ : IsFullSupportPrior S π) (hq : IsSimplexDist S q) (hθ : 0 < θ) :
    (∑ u ∈ S, q u * ℓ u) ≤
      riskSensitiveValue S π ℓ θ + (1 / θ) * ProbabilityCore.klDiv S q π := by
  have hGap := dv_gap_eq_kl S π ℓ q hπ hq hθ
  have hTilt := tiltedLaw_isFullSupportPrior S π ℓ θ hπ
  have hKlNonneg : 0 ≤ ProbabilityCore.klDiv S q (tiltedLaw S π ℓ θ) :=
    ProbabilityCore.klDiv_nonneg S q (tiltedLaw S π ℓ θ)
      hq.1 hq.2 (fun u hu => (hTilt.1 u hu).le) hTilt.2
      (fun u hu hZero => absurd hZero (hTilt.1 u hu).ne')
  have hPen : 0 ≤ (1 / θ) * ProbabilityCore.klDiv S q (tiltedLaw S π ℓ θ) :=
    mul_nonneg (one_div_nonneg.mpr hθ.le) hKlNonneg
  unfold dvObjective at hGap
  linarith

/-- **Regime Split Between Safe Mean and Tail Collapse (`theta_regime_split_mean_safe_tail_collapse`):**
Whenever the prior expectation is strictly negative (`E_π[ℓ] < 0`) while the worst-case tail loss
is strictly positive (`0 < S.sup' hNe ℓ`), low-`θ` summaries report `Λ_θ(ℓ) < 0` on an open window
`(0, δ)` whereas high-`θ` readouts detect `0 < Λ_θ(ℓ)` for all `θ ≥ Θ`. -/
theorem theta_regime_split_mean_safe_tail_collapse {U : Type*} (S : Finset U) (hNe : S.Nonempty)
    (π ℓ : U → ℝ) (hπ : IsFullSupportPrior S π)
    (hMean : (∑ u ∈ S, π u * ℓ u) < 0)
    (hSup : 0 < S.sup' hNe ℓ) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ θ : ℝ, 0 < θ → θ < δ → riskSensitiveValue S π ℓ θ < 0) ∧
    (∃ Θ : ℝ, 0 < Θ ∧ ∀ θ : ℝ, Θ ≤ θ → 0 < riskSensitiveValue S π ℓ θ) := by
  constructor
  · have hLimZero := tendsto_riskSensitiveValue_zero_right S π ℓ hπ
    have hEvZero : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        riskSensitiveValue S π ℓ θ < 0 :=
      hLimZero.eventually (eventually_lt_nhds hMean)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hEvZero
    obtain ⟨δ, hδPos, hδLt⟩ := hEvZero
    refine ⟨δ, hδPos, fun θ hθPos hθLt => ?_⟩
    have hDist : dist θ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hθPos]
      exact hθLt
    exact hδLt hDist hθPos
  · have hLimTop := tendsto_riskSensitiveValue_atTop S hNe π ℓ hπ
    have hEvTop : ∀ᶠ θ in Filter.atTop, 0 < riskSensitiveValue S π ℓ θ :=
      hLimTop.eventually (eventually_gt_nhds hSup)
    obtain ⟨Θ₀, hΘ₀⟩ := Filter.eventually_atTop.mp hEvTop
    refine ⟨max Θ₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right Θ₀ 1), fun θ hθ => ?_⟩
    exact hΘ₀ θ (le_trans (le_max_left Θ₀ 1) hθ)

/-- **Concrete `Bool` Regime-Split Witness (`theta_regime_split_bool_witness`):**
On `S := Finset.univ : Finset Bool` with uniform prior `π = 1/2` and observable
`ℓ false = -1`, `ℓ true = 1/2`:
- Mean loss is negative (`E_π[ℓ] = -1/4 < 0`) and worst-case loss is positive (`sup' = 1/2 > 0`).
- Explicit finite separation holds at `θ = 1/2` (`Λ_{1/2}(ℓ) < 0`) vs `θ = 2` (`0 < Λ_2(ℓ)`),
  alongside the full asymptotic regime split. -/
theorem theta_regime_split_bool_witness :
    let S : Finset Bool := Finset.univ
    let π : Bool → ℝ := fun _ => (1 / 2 : ℝ)
    let ℓ : Bool → ℝ := fun b => if b then (1 / 2 : ℝ) else (-1 : ℝ)
    have hNe : S.Nonempty := ⟨false, Finset.mem_univ false⟩
    IsFullSupportPrior S π ∧
      (∑ u ∈ S, π u * ℓ u) = -(1 / 4 : ℝ) ∧
      S.sup' hNe ℓ = (1 / 2 : ℝ) ∧
      riskSensitiveValue S π ℓ (1 / 2) < 0 ∧
      0 < riskSensitiveValue S π ℓ 2 := by
  intro S π ℓ hNe
  have hπ : IsFullSupportPrior S π := by
    refine ⟨fun _ _ => by norm_num, ?_⟩
    simp [S, π]
  have hMeanEq : (∑ u ∈ S, π u * ℓ u) = -(1 / 4 : ℝ) := by
    simp [S, π, ℓ]
    norm_num
  have hSupEq : S.sup' hNe ℓ = (1 / 2 : ℝ) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun b _ => ?_
      cases b <;> (simp [ℓ]; try norm_num)
    · exact Finset.le_sup' (f := ℓ) (Finset.mem_univ true)
  have hLow : riskSensitiveValue S π ℓ (1 / 2) < 0 := by
    have hZPos : 0 < partitionFn S π ℓ (1 / 2) := partitionFn_pos S π ℓ (1 / 2) hπ
    have hZEq : partitionFn S π ℓ (1 / 2) =
        (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) + (1 / 2 : ℝ) * Real.exp (1 / 4 : ℝ) := by
      simp only [partitionFn, S, π, ℓ, Fintype.sum_bool]
      norm_num
      ring
    have hExpHalfRaw := Real.add_one_lt_exp (x := (1 / 2 : ℝ)) (by norm_num)
    have hExpHalf : (3 / 2 : ℝ) < Real.exp (1 / 2 : ℝ) := by linarith
    have hExpNegHalf : Real.exp (-(1 / 2 : ℝ)) < (2 / 3 : ℝ) := by
      rw [Real.exp_neg]
      have hInv : (Real.exp (1 / 2 : ℝ))⁻¹ < (3 / 2 : ℝ)⁻¹ :=
        inv_strictAnti₀ (by norm_num) hExpHalf
      linarith [show (3 / 2 : ℝ)⁻¹ = (2 / 3 : ℝ) by norm_num]
    have hExpQuarter : Real.exp (1 / 4 : ℝ) < (4 / 3 : ℝ) := by
      have hB := Real.exp_bound_div_one_sub_of_interval' (x := (1 / 4 : ℝ))
        (by norm_num) (by norm_num)
      linarith [show (1 : ℝ) / (1 - (1 / 4 : ℝ)) = (4 / 3 : ℝ) by norm_num]
    have hZLtOne : partitionFn S π ℓ (1 / 2) < 1 := by
      rw [hZEq]
      linarith
    have hLogNeg : Real.log (partitionFn S π ℓ (1 / 2)) < 0 :=
      Real.log_neg hZPos hZLtOne
    unfold riskSensitiveValue
    have hTwoPos : (0 : ℝ) < 1 / (1 / 2 : ℝ) := by norm_num
    nlinarith
  have hHigh : 0 < riskSensitiveValue S π ℓ 2 := by
    have hZEq : partitionFn S π ℓ 2 =
        (1 / 2 : ℝ) * Real.exp (-2 : ℝ) + (1 / 2 : ℝ) * Real.exp (1 : ℝ) := by
      simp only [partitionFn, S, π, ℓ, Fintype.sum_bool]
      norm_num
      ring
    have hExpPos : 0 < Real.exp (-2 : ℝ) := Real.exp_pos (-2 : ℝ)
    have hExpOneRaw := Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero
    have hExpOne : (2 : ℝ) < Real.exp (1 : ℝ) := by linarith
    have hOneLtZ : 1 < partitionFn S π ℓ 2 := by
      rw [hZEq]
      linarith
    have hLogPos : 0 < Real.log (partitionFn S π ℓ 2) := Real.log_pos hOneLtZ
    unfold riskSensitiveValue
    have hHalfPos : (0 : ℝ) < 1 / (2 : ℝ) := by norm_num
    nlinarith
  exact ⟨hπ, hMeanEq, hSupEq, hLow, hHigh⟩

/-- **Worst-Case Risk-Sensitive Recovery of `L1` `totalBurden` (`riskSensitive_atTop_recovers_l1_totalBurden`):**
Joins `GenerativeViability.dv_atTop_min_act_recovers_totalBurden` to `realReserveComp`: minimizing
`riskSensitiveValue + ifaceDraw` over finite actions `a ∈ acts` converges as `θ → +∞` to the exact
`L1` `GenerativeViability.totalBurden`, and any reserve starting at `floor + v ≤ res₀` with
nonnegative renewal sustains `floor ≤ res₁` across a worst-case step of draw `v`. -/
theorem riskSensitive_atTop_recovers_l1_totalBurden {U Act : Type} [DecidableEq U] [DecidableEq Act]
    (xs : List U) (acts : List Act) (hActs : acts ≠ [])
    (stepDraw : U → Act → Nat) (ifaceDraw : GenerativeViability.Partition U → Nat)
    (O : GenerativeViability.Partition U) (b : Nat)
    (hFibNe : GenerativeViability.fiber xs O b ≠ [])
    (π : U → ℝ)
    (hπ : IsFullSupportPrior (GenerativeViability.fiber xs O b).toFinset π) :
    let F := (GenerativeViability.fiber xs O b).toFinset
    let hActsNe : acts.toFinset.Nonempty := GenerativeViability.listToFinset_nonempty hActs
    let actValue : ℝ → Act → ℝ := fun θ a =>
      riskSensitiveValue F π (fun u => (stepDraw u a : ℝ)) θ + (ifaceDraw O : ℝ)
    ∃ v : Nat,
      GenerativeViability.totalBurden xs acts (fun u a => .fin (stepDraw u a)) ifaceDraw O b =
        .fin v ∧
      Filter.Tendsto (fun θ => acts.toFinset.inf' hActsNe (actValue θ))
        Filter.atTop (nhds (v : ℝ)) ∧
      (∀ res₀ floor renew res₁ : ℝ,
        floor + (v : ℝ) ≤ res₀ → 0 ≤ renew →
        realReserveComp.step res₀ ((v : ℝ), renew) res₁ → floor ≤ res₁) := by
  intro F hActsNe actValue
  obtain ⟨v, hTot, hLim⟩ :=
    GenerativeViability.dv_atTop_min_act_recovers_totalBurden
      xs acts hActs stepDraw ifaceDraw O b hFibNe π hπ
  refine ⟨v, hTot, hLim, ?_⟩
  intro res₀ floor renew res₁ hHeadroom hRenew hStep
  change res₁ = res₀ + renew - (v : ℝ) at hStep
  linarith

end StructuralRecurrenceDynamics
