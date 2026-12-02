import OverlappingBoundaries.Core
import OperationalSpace.WillemsDissipative
import ConstructiveSynthesis.APSSelfGeneration
import Becoming.EvaluativeIndependence
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Overlapping Boundary-Maintaining Systems: Escalation Gain, Causal Pass-Through, and 4-Regime Synthesis (`OverlappingBoundaries.DynamicsAndRegimes`)

2 December 2026 (Row `OB1`). Mathlib periphery join connecting `OverlappingBoundaries.Core` (`L1`, `0`
axioms) to `OperationalSpace.Willems`, `ConstructiveSynthesis.APS`, and `Becoming.EvaluativeIndependence`:

1. **Boundary-Defense Pushback Gain & Friction (`effectiveGain`, `friction_flips_identical_sensitivity_from_escalation_to_viability`):**
   - When two boundary-maintaining systems push back against overlaps with retaliatory sensitivity
     `kᵢ ≥ 0` and physical/institutional damping `μᵢ ≥ 0`, the effective cross-feedback gain is
     `γᵢ = kᵢ / (1 + μᵢ)`.
   - Calls `OperationalSpace.Willems.quadratic_small_gain_certifies_kernel` (`γ₁ * γ₂ ≤ 1 → Viability.Kernel`)
     and `OperationalSpace.Willems.small_gain_gt_one_escapes_parametric` (`1 < γ₁ * γ₂ → finite escape`).
   - Proves a sharp separation for physical vs. frictionless symbolic/belief boundaries: for identical
     sensitivities `k₁, k₂ > 0` with `1 < k₁ * k₂`, zero friction (`μ₁ = μ₂ = 0`) guarantees finite-time
     blowup, whereas damping `(1 + μ₁) * (1 + μ₂) ≥ k₁ * k₂` flips the exact same overlap into eternal
     `Becoming.Viability.Kernel`.

2. **Looking at the Whole Situation — Causal Pass-Through & Strategic Phase Flip (`WholeSituationSpec`, `wider_coupling_flips_cooperation_threshold`):**
   - Models unilateral grab temptation `g > 0`, wider shared-substrate fight burden `fightBurden > 0`,
     and causal pass-through coupling `α ∈ [0, 1]` with `effectiveTemptation g fightBurden α := g - α * fightBurden`.
   - Proves `gc2DeltaCrit` is strictly lowered by wider coupling (`α > 0`).
   - Proves the exact repeated-game phase flip: when narrow framing (`α = 0`) falls below the
     patience threshold (`δ * (1 - γ) < (1 - δ) * g`), `ConstructiveSynthesis.APS.coop_impossible_below_threshold`
     rules out full cooperation in every PPE; when wider coupling (`α > 0`) brings effective temptation
     within threshold, `ConstructiveSynthesis.APS.coop_in_selfGenSet_iff` and `mem_selfGenSet_iff_ppe`
     extract a guardian-free cooperative PPE.
   - Proves `strong_passthrough_eliminates_one_shot_temptation`: when `g < α * fightBurden`, even a
     single-step unilateral grab becomes strictly worse than mutual restraint.

3. **Unified 4-Regime Synthesis (`overlapping_boundaries_four_regime_synthesis`):**
   - Joins all four regimes in one theorem by proof term:
     (I) True Infeasibility (`¬ ReachableProvision`),
     (II) Avoidable Escalation / Narrow-Frame Trap (`small_gain_gt_one_escapes_parametric` + `coop_impossible_below_threshold`),
     (III) Cooperative Coexistence via Dimensional Widening, Damping, Wider Pass-Through, and Floor-Gated Open Interfaces,
     (IV) Honest Firewall 2 Limit (`coexistence_preserves_not_entails`).

All declarations depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`),
with `0` `sorry`/`admit`, `0` `private`/`lemma`/`class`, and `0` disallowed market terms.
-/

namespace OverlappingBoundaries

open Becoming
open OperationalSpace.Willems
open ConstructiveSynthesis.APS

/-! ## 1. Boundary-Defense Pushback Gain & Friction Separation -/

/-- Effective boundary-defense gain under raw retaliatory sensitivity `k ≥ 0` and damping/friction `μ ≥ 0`. -/
noncomputable def effectiveGain (k μ : ℝ) : ℝ :=
  k / (1 + μ)

theorem effectiveGain_nonneg {k μ : ℝ} (hk : 0 ≤ k) (hμ : 0 ≤ μ) :
    0 ≤ effectiveGain k μ := by
  unfold effectiveGain
  positivity

theorem effectiveGain_pos {k μ : ℝ} (hk : 0 < k) (hμ : 0 ≤ μ) :
    0 < effectiveGain k μ := by
  unfold effectiveGain
  positivity

theorem effectiveGain_zero_friction (k : ℝ) : effectiveGain k 0 = k := by
  unfold effectiveGain
  norm_num

/-- Parameter bundle for two coupled boundary-maintaining systems with retaliatory sensitivities
`k₁, k₂` and damping/friction `μ₁, μ₂`. -/
structure OverlapPushbackParams where
  k₁ : ℝ
  k₂ : ℝ
  μ₁ : ℝ
  μ₂ : ℝ
  hk₁ : 0 ≤ k₁
  hk₂ : 0 ≤ k₂
  hμ₁ : 0 ≤ μ₁
  hμ₂ : 0 ≤ μ₂

/-- **Damped Overlap Boundary Pushback Certifies Eternal Viability (`Willems` join):**
Whenever friction/damping brings the effective cross-feedback gain product to `≤ 1`, the coupled
pushback loop stays inside `smallGainStorage ≤ R` forever (`Becoming.Viability.Kernel`). -/
theorem overlap_pushback_damped_certifies_kernel (P : OverlapPushbackParams)
    (hDamped : effectiveGain P.k₁ P.μ₁ * effectiveGain P.k₂ P.μ₂ ≤ 1)
    {X₁ X₂ : Type}
    (C₁ : RelDissipative X₁ ℝ ℝ) (C₂ : RelDissipative X₂ ℝ ℝ)
    (hSup₁ : ∀ u y, C₁.supplyRate u y ≤ (effectiveGain P.k₁ P.μ₁) ^ 2 * u ^ 2 - y ^ 2)
    (hSup₂ : ∀ u y, C₂.supplyRate u y ≤ (effectiveGain P.k₂ P.μ₂) ^ 2 * u ^ 2 - y ^ 2)
    (R : ℝ) {guard : X₁ × X₂ → Prop}
    (hGuard : ∀ x, smallGainStorage C₁ C₂ (effectiveGain P.k₁ P.μ₁) (effectiveGain P.k₂ P.μ₂) x ≤ R → guard x)
    {x : X₁ × X₂}
    (hx : smallGainStorage C₁ C₂ (effectiveGain P.k₁ P.μ₁) (effectiveGain P.k₂ P.μ₂) x ≤ R) :
    Becoming.Viability.Kernel (crossFeedbackProcess C₁ C₂) guard x :=
  quadratic_small_gain_certifies_kernel C₁ C₂
    (effectiveGain P.k₁ P.μ₁) (effectiveGain P.k₂ P.μ₂) R
    (effectiveGain_nonneg P.hk₁ P.hμ₁) (effectiveGain_nonneg P.hk₂ P.hμ₂)
    hDamped hSup₁ hSup₂ hGuard hx

/-- **Undamped Overlap Pushback Escapes Every Finite Bound (`Willems` join):**
Whenever `0 < effectiveGain k₁ μ₁`, `0 < effectiveGain k₂ μ₂`, and `1 < γ₁ * γ₂`, every nonzero
initial perturbation escapes every finite positive-weighted bound in finitely many steps. -/
theorem overlap_pushback_undamped_escapes
    {k₁ k₂ μ₁ μ₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (hEsc : 1 < effectiveGain k₁ μ₁ * effectiveGain k₂ μ₂)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ≠ (0, 0))
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (R : ℝ) :
    (∃ n : Nat,
      Becoming.Reach (crossFeedbackProcess (gainComp (effectiveGain k₁ μ₁)) (gainComp (effectiveGain k₂ μ₂)))
        x₀ ((gainLoopRun (effectiveGain k₁ μ₁) (effectiveGain k₂ μ₂) x₀).state (2 * n)) ∧
      R < w₁ * (gainComp (effectiveGain k₁ μ₁)).storage
              ((gainLoopRun (effectiveGain k₁ μ₁) (effectiveGain k₂ μ₂) x₀).state (2 * n)).1 +
          w₂ * (gainComp (effectiveGain k₂ μ₂)).storage
              ((gainLoopRun (effectiveGain k₁ μ₁) (effectiveGain k₂ μ₂) x₀).state (2 * n)).2) ∧
    ¬ Becoming.Viability.Kernel
        (crossFeedbackProcess (gainComp (effectiveGain k₁ μ₁)) (gainComp (effectiveGain k₂ μ₂)))
        (fun x => w₁ * (gainComp (effectiveGain k₁ μ₁)).storage x.1 +
                  w₂ * (gainComp (effectiveGain k₂ μ₂)).storage x.2 ≤ R) x₀ :=
  small_gain_gt_one_escapes_parametric
    (effectiveGain_pos hk₁ hμ₁) (effectiveGain_pos hk₂ hμ₂) hEsc hx₀ hw₁ hw₂ R

/-- **Friction Separation (Physical Territory vs. Frictionless Symbolic/Alignment Overlap):**
For IDENTICAL boundary-defense sensitivities `k₁, k₂ > 0` with `1 < k₁ * k₂`:
- at zero friction (`μ₁ = μ₂ = 0`), every nonzero overlap perturbation escapes every bound in
  finitely many steps (`¬ Viability.Kernel`);
- with damping `μ₁, μ₂ ≥ 0` satisfying `k₁ * k₂ ≤ (1 + μ₁) * (1 + μ₂)`, the exact same linear-gain
  loop becomes eternally viable (`Viability.Kernel`). -/
theorem friction_flips_identical_sensitivity_from_escalation_to_viability
    {k₁ k₂ μ₁ μ₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hUnstable : 1 < k₁ * k₂)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hDamped : k₁ * k₂ ≤ (1 + μ₁) * (1 + μ₂))
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ≠ (0, 0)) (R : ℝ)
    (hx₀Bound : smallGainStorage (gainComp (effectiveGain k₁ μ₁)) (gainComp (effectiveGain k₂ μ₂))
      (effectiveGain k₁ μ₁) (effectiveGain k₂ μ₂) x₀ ≤ R) :
    (¬ Becoming.Viability.Kernel
        (crossFeedbackProcess (gainComp (effectiveGain k₁ 0)) (gainComp (effectiveGain k₂ 0)))
        (fun x => smallGainStorage (gainComp (effectiveGain k₁ 0)) (gainComp (effectiveGain k₂ 0))
          (effectiveGain k₁ 0) (effectiveGain k₂ 0) x ≤ R) x₀) ∧
    Becoming.Viability.Kernel
      (crossFeedbackProcess (gainComp (effectiveGain k₁ μ₁)) (gainComp (effectiveGain k₂ μ₂)))
      (fun x => smallGainStorage (gainComp (effectiveGain k₁ μ₁)) (gainComp (effectiveGain k₂ μ₂))
        (effectiveGain k₁ μ₁) (effectiveGain k₂ μ₂) x ≤ R) x₀ := by
  have hEsc0 : 1 < effectiveGain k₁ 0 * effectiveGain k₂ 0 := by
    rw [effectiveGain_zero_friction, effectiveGain_zero_friction]
    exact hUnstable
  have hUndamped := overlap_pushback_undamped_escapes hk₁ hk₂ le_rfl le_rfl hEsc0 hx₀
    zero_lt_one (smallGainWeight₂_pos (effectiveGain k₁ 0) (effectiveGain k₂ 0)) R
  have hNotKern :
      ¬ Becoming.Viability.Kernel
          (crossFeedbackProcess (gainComp (effectiveGain k₁ 0)) (gainComp (effectiveGain k₂ 0)))
          (fun x => smallGainStorage (gainComp (effectiveGain k₁ 0)) (gainComp (effectiveGain k₂ 0))
            (effectiveGain k₁ 0) (effectiveGain k₂ 0) x ≤ R) x₀ := by
    simpa [smallGainStorage] using hUndamped.2
  have hProdLe : effectiveGain k₁ μ₁ * effectiveGain k₂ μ₂ ≤ 1 := by
    unfold effectiveGain
    have hden : 0 < (1 + μ₁) * (1 + μ₂) := by positivity
    rw [div_mul_div_comm, div_le_one hden]
    exact hDamped
  let P : OverlapPushbackParams := ⟨k₁, k₂, μ₁, μ₂, le_of_lt hk₁, le_of_lt hk₂, hμ₁, hμ₂⟩
  have hKern := overlap_pushback_damped_certifies_kernel P hProdLe
    (gainComp (effectiveGain k₁ μ₁)) (gainComp (effectiveGain k₂ μ₂))
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) R (fun _ h => h) hx₀Bound
  exact ⟨hNotKern, hKern⟩

/-! ## 2. Whole-Situation Causal Pass-Through & Strategic Phase Flip -/

/-- Effective temptation for unilateral boundary grab when wider causal pass-through couples
a fraction `α` of the shared-substrate fight burden `fightBurden` into the agent's objective. -/
noncomputable def effectiveTemptation (g fightBurden α : ℝ) : ℝ :=
  g - α * fightBurden

/-- Specification for a two-system overlap with narrow grab temptation `g`, shared-substrate fight
burden `fightBurden`, monitoring noise `γ`, discount `δ`, and loss parameter `l`. -/
structure WholeSituationSpec where
  δ : ℝ
  hδ0 : 0 < δ
  hδ1 : δ < 1
  γ : ℝ
  hγ0 : 0 ≤ γ
  hγ1 : γ < 1
  g : ℝ
  hg : 0 < g
  fightBurden : ℝ
  hFight : 0 < fightBurden
  l : ℝ
  hgl : g ≤ l

/-- Induced `GuardedCommons2Spec` under pass-through weight `α`, provided net temptation remains positive. -/
noncomputable def WholeSituationSpec.toGameSpec (W : WholeSituationSpec) (α : ℝ)
    (hEffPos : 0 < effectiveTemptation W.g W.fightBurden α) (hα0 : 0 ≤ α) :
    GuardedCommons2Spec where
  δ := W.δ
  hδ0 := W.hδ0
  hδ1 := W.hδ1
  γ := W.γ
  hγ0 := W.hγ0
  hγ1 := W.hγ1
  g := effectiveTemptation W.g W.fightBurden α
  hg := hEffPos
  l := W.l
  hgl := by
    unfold effectiveTemptation
    have hmul : 0 ≤ α * W.fightBurden := mul_nonneg hα0 (le_of_lt W.hFight)
    linarith [W.hgl]

/-- **Wider Causal Pass-Through Strictly Lowers the Critical Patience Threshold (`gc2DeltaCrit`):**
Coupling `α > 0` of the shared fight burden reduces `gc2DeltaCrit` strictly below the narrow-frame
threshold `gc2DeltaCrit g γ`. -/
theorem wider_passthrough_lowers_deltaCrit {g fightBurden α γ : ℝ}
    (hFight : 0 < fightBurden) (hα : 0 < α) (hγ : γ < 1)
    (hEffPos : 0 < effectiveTemptation g fightBurden α) :
    gc2DeltaCrit (effectiveTemptation g fightBurden α) γ < gc2DeltaCrit g γ := by
  unfold gc2DeltaCrit effectiveTemptation
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hEffLt : g - α * fightBurden < g := by
    have hmul : 0 < α * fightBurden := mul_pos hα hFight
    linarith
  have hEff0 : 0 < g - α * fightBurden := hEffPos
  have hd1 : 0 < g - α * fightBurden + 1 - γ := by linarith
  have hd2 : 0 < g + 1 - γ := by linarith
  rw [div_lt_div_iff₀ hd1 hd2]
  nlinarith

/-- **Strategic Phase Flip via Wider Causal Pass-Through (`APS` join):**
On the exact same underlying overlap `W`:
1. Under narrow framing (`α = 0`), if `δ * (1 - γ) < (1 - δ) * g`, no PPE achieves full cooperation
   (`coop_impossible_below_threshold`).
2. Under wider causal pass-through (`α > 0`, `0 < g - α * fightBurden`), if
   `(1 - δ) * (g - α * fightBurden) ≤ δ * (1 - γ)`, cooperation becomes guardian-free
   self-generating (`gc2CoopVec ∈ SelfGenSet`) with an explicit PPE strategy (`IsPublicPerfectEq`),
   AND mutual fight `(0, 0)` still remains in `SelfGenSet` (Firewall 2: `coexistence_preserves_not_entails`). -/
theorem wider_coupling_flips_cooperation_threshold (W : WholeSituationSpec) (α : ℝ)
    (hα : 0 < α)
    (hEffPos : 0 < effectiveTemptation W.g W.fightBurden α)
    (hNarrowFail : W.δ * (1 - W.γ) < (1 - W.δ) * W.g)
    (hWidePass : (1 - W.δ) * effectiveTemptation W.g W.fightBurden α ≤ W.δ * (1 - W.γ)) :
    let specNarrow := W.toGameSpec 0 (by simpa [effectiveTemptation] using W.hg) le_rfl
    let specWide := W.toGameSpec α hEffPos (le_of_lt hα)
    (∀ v ∈ SelfGenSet (gc2Game specNarrow) 1, v.1 0 + v.1 1 < 2) ∧
    gc2CoopVec specNarrow ∉ SelfGenSet (gc2Game specNarrow) 1 ∧
    gc2DeltaCrit (effectiveTemptation W.g W.fightBurden α) W.γ < gc2DeltaCrit W.g W.γ ∧
    gc2CoopVec specWide ∈ SelfGenSet (gc2Game specWide) 1 ∧
    (∃ σC VC, VC [] = gc2CoopVec specWide ∧ IsPublicPerfectEq (gc2Game specWide) σC VC) ∧
    gc2DefectVec specWide ∈ SelfGenSet (gc2Game specWide) 1 := by
  intro specNarrow specWide
  have hNarrow : (∀ v ∈ SelfGenSet (gc2Game specNarrow) 1, v.1 0 + v.1 1 < 2) ∧
      gc2CoopVec specNarrow ∉ SelfGenSet (gc2Game specNarrow) 1 :=
    coop_impossible_below_threshold specNarrow
      (by simpa [specNarrow, WholeSituationSpec.toGameSpec, effectiveTemptation] using hNarrowFail)
  have hCritLt := wider_passthrough_lowers_deltaCrit W.hFight hα W.hγ1 hEffPos
  have hWideMem : gc2CoopVec specWide ∈ SelfGenSet (gc2Game specWide) 1 :=
    (coop_in_selfGenSet_iff specWide).mpr hWidePass
  have hWidePPE := (mem_selfGenSet_iff_ppe (gc2Game specWide) (gc2CoopVec specWide)).mp hWideMem
  have hDefMem : gc2DefectVec specWide ∈ SelfGenSet (gc2Game specWide) 1 :=
    always_defect_in_selfGenSet specWide
  exact ⟨hNarrow.1, hNarrow.2, hCritLt, hWideMem, hWidePPE, hDefMem⟩

/-- **Strong Pass-Through Eliminates One-Shot Grab Temptation:**
When causal pass-through couples enough of the shared-substrate fight burden (`g < α * fightBurden`),
even a single-step unilateral grab yields strictly less than mutual cooperation (`1 + (g - α * fightBurden) < 1`). -/
theorem strong_passthrough_eliminates_one_shot_temptation {g fightBurden α : ℝ}
    (hStrong : g < α * fightBurden) :
    1 + effectiveTemptation g fightBurden α < 1 := by
  unfold effectiveTemptation
  linarith

/-! ## 3. Unified Four-Regime Synthesis -/

/-- **Unified 4-Regime Synthesis of Overlapping Boundary-Maintaining Systems:**
Joins every regime in one theorem by proof term across `OverlappingBoundaries.Core`,
`OperationalSpace.Willems`, `ConstructiveSynthesis.APS`, and `Becoming.EvaluativeIndependence`:
- **Regime I (True Narrow Infeasibility):** Rival overlap on a single condition with insufficient
  provision has `¬ ReachableProvision` and no feasible `Division`.
- **Regime II (Avoidable Escalation / Narrow-Frame Trap):** Positive sensitivity with zero friction
  (`1 < k₁ * k₂`) escapes every finite bound (`¬ Viability.Kernel`), and narrow framing below
  patience threshold prevents full cooperation in every PPE (`coop_impossible_below_threshold`).
- **Regime III (Cooperative Coexistence):** Dimensional widening (`divisionOfReachableProvision`),
  damping (`quadratic_small_gain_certifies_kernel`), wider causal pass-through (`coop_in_selfGenSet_iff`),
  and floor-gated plural coexistence (`plural_mixed_preferences_coexist_viably`) each restore viability
  without forcing identical internal objectives.
- **Regime IV (Honest Firewall 2 Limit):** Mutual fight `(0, 0)` stays in `SelfGenSet` alongside
  cooperation `(1, 1)`, and bare parameter-independent dynamics entail neither (`coexistence_preserves_not_entails`). -/
theorem overlapping_boundaries_four_regime_synthesis
    (need cap : Bool → Nat)
    (hNarrowRival : cap false < need false + need true)
    (hA_fits : need false ≤ cap false)
    (hTotal_fits : need false + need true ≤ cap false + cap true)
    (floor R₀ Y dL dR : Nat) (hInit : floor ≤ R₀) (hL : dL ≤ Y) (hR : dR ≤ Y)
    {k₁ k₂ μ₁ μ₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hUnstable : 1 < k₁ * k₂)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hDamped : k₁ * k₂ ≤ (1 + μ₁) * (1 + μ₂))
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ≠ (0, 0)) (R : ℝ)
    (hx₀Bound : smallGainStorage (gainComp (effectiveGain k₁ μ₁)) (gainComp (effectiveGain k₂ μ₂))
      (effectiveGain k₁ μ₁) (effectiveGain k₂ μ₂) x₀ ≤ R)
    (W : WholeSituationSpec) (α : ℝ) (hα : 0 < α)
    (hEffPos : 0 < effectiveTemptation W.g W.fightBurden α)
    (hNarrowFail : W.δ * (1 - W.γ) < (1 - W.δ) * W.g)
    (hWidePass : (1 - W.δ) * effectiveTemptation W.g W.fightBurden α ≤ W.δ * (1 - W.γ)) :
    let specNarrow := W.toGameSpec 0 (by simpa [effectiveTemptation] using W.hg) le_rfl
    let specWide := W.toGameSpec α hEffPos (le_of_lt hα)
    (¬ DivisionAcrossConditions.ReachableProvision narrowOverlapAccess [false, true] [false, true] need cap ∧
     ¬ Nonempty (DivisionAcrossConditions.Division narrowOverlapAccess [false, true] [false, true] need cap)) ∧
    ((¬ Becoming.Viability.Kernel
        (crossFeedbackProcess (gainComp (effectiveGain k₁ 0)) (gainComp (effectiveGain k₂ 0)))
        (fun x => smallGainStorage (gainComp (effectiveGain k₁ 0)) (gainComp (effectiveGain k₂ 0))
          (effectiveGain k₁ 0) (effectiveGain k₂ 0) x ≤ R) x₀) ∧
     gc2CoopVec specNarrow ∉ SelfGenSet (gc2Game specNarrow) 1) ∧
    (Nonempty (DivisionAcrossConditions.Division widenedOverlapAccess [false, true] [false, true] need cap) ∧
     Becoming.Viability.Kernel
       (crossFeedbackProcess (gainComp (effectiveGain k₁ μ₁)) (gainComp (effectiveGain k₂ μ₂)))
       (fun x => smallGainStorage (gainComp (effectiveGain k₁ μ₁)) (gainComp (effectiveGain k₂ μ₂))
         (effectiveGain k₁ μ₁) (effectiveGain k₂ μ₂) x ≤ R) x₀ ∧
     gc2CoopVec specWide ∈ SelfGenSet (gc2Game specWide) 1 ∧
     Viability.Kernel (GenerativeViability.SharedPoolProcess (fun r => (r + Y) - dL)) (fun r => floor ≤ r) R₀ ∧
     Viability.Kernel (GenerativeViability.SharedPoolProcess (fun r => (r + Y) - dR)) (fun r => floor ≤ r) R₀) ∧
    (let law : GuardedCommons2Spec → (Fin 2 → ℝ) → Prop :=
      fun Q _ => gc2CoopVec Q ∈ SelfGenSet (gc2Game Q) 1 ∧
                 gc2DefectVec Q ∈ SelfGenSet (gc2Game Q) 1
     Becoming.EvaluativeIndependence.Independent law ∧
     ¬ (∀ Q v, law Q v →
         (∃ hv, (⟨v, hv⟩ : BoxVec 2 (gc2Game Q).bound) ∈ SelfGenSet (gc2Game Q) 1) →
         v = fun _ => 1) ∧
     ¬ (∀ Q v, law Q v →
         (∃ hv, (⟨v, hv⟩ : BoxVec 2 (gc2Game Q).bound) ∈ SelfGenSet (gc2Game Q) 1) →
         v = fun _ => 0)) := by
  intro specNarrow specWide
  have hDiv := widening_boundary_resolves_rival_overlap need cap hNarrowRival hA_fits hTotal_fits
  have hFric := friction_flips_identical_sensitivity_from_escalation_to_viability
    hk₁ hk₂ hUnstable hμ₁ hμ₂ hDamped hx₀ R hx₀Bound
  have hStrat := wider_coupling_flips_cooperation_threshold W α hα hEffPos hNarrowFail hWidePass
  have hPlural := GenerativeViability.plural_mixed_preferences_coexist_viably floor R₀ Y dL dR hInit hL hR
  have hFire := coexistence_preserves_not_entails specWide hWidePass
  exact ⟨⟨hDiv.1, hDiv.2.1⟩,
    ⟨hFric.1, hStrat.2.1⟩,
    ⟨hDiv.2.2.2, hFric.2, hStrat.2.2.2.1, hPlural.2.2.2.1, hPlural.2.2.2.2⟩,
    ⟨hFire.2.2.2.1, hFire.2.2.2.2.1, hFire.2.2.2.2.2⟩⟩

end OverlappingBoundaries
