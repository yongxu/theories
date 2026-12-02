import SymbolicFlow.Core
import OperationalSpace.WillemsDissipative
import ConstructiveSynthesis.APSSelfGeneration
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Symbolic Flow Dynamics: Write-Access Separation & Reflective-Pause Damping (`SymbolicFlow.Dynamics`)

3 December 2026 (Rows `SF1`–`SF2`). Mathlib L2 operational & strategic formalization joining
`SymbolicFlow.Core` (`L1`, `0` axioms) with `ConstructiveSynthesis.APS` and
`OperationalSpace.Willems`:

1. **Trust-Flow Self-Generation vs. Extractive Hijack (`SymbolicOrgGame`, `APS` join):**
   - `effectiveHijackTemptation g trustLoss α := g - α * trustLoss` models how write-access
     separation / residual pass-through coupling `α ∈ [0, 1]` internalizes shared trust erosion
     into the symbolic channel.
   - `write_access_separation_lowers_trust_threshold`: strictly lowers `gc2DeltaCrit`.
   - `trust_flow_phase_flip_under_separation`: proves the exact repeated-game phase flip — under
     uncoupled proxy write-access (`α = 0`), honest trust-flow cooperation is impossible in every
     PPE (`coop_impossible_below_threshold`), whereas under write-access separation / pass-through
     (`α > 0`), guardian-free honest symbolic flow self-generates (`gc2CoopVec ∈ SelfGenSet`)
     with an explicit `IsPublicPerfectEq` strategy, while extractive breakdown `(0, 0)` remains
     in `SelfGenSet` (Firewall 2).
   - `full_passthrough_eliminates_one_shot_hijack`: when `g < α * trustLoss`, even a single-step
     unilateral symbolic hijack is strictly worse than honest flow.

2. **Affective Amplification vs. Reflective-Pause Damping (`dampedSymbolicGain`, `Willems` join):**
   - `dampedSymbolicGain k μ := k / (1 + μ)` models mutual symbolic-valence sensitivity `k ≥ 0`
     tempered by reflective pause / recalibration damping `μ ≥ 0`.
   - `affective_amplification_vs_reflective_pause_dichotomy`: for identical sensitivities
     `k₁, k₂ > 0` with `1 < k₁ * k₂`, un-damped symbolic amplification (`μ₁ = μ₂ = 0`) escapes
     every finite storage bound (`small_gain_gt_one_escapes_parametric`), whereas reflective-pause
     damping `(1 + μ₁) * (1 + μ₂) ≥ k₁ * k₂` certifies eternal `Becoming.Viability.Kernel`
     (`quadratic_small_gain_certifies_kernel`).

3. **Unified Five-Pillar Synthesis (`symbolic_flow_unified_synthesis`):**
   - Joins all five pillars + Firewall 2 by proof term across `SymbolicFlow.Core`,
     `ConstructiveSynthesis.APS`, `OperationalSpace.Willems`, and `Becoming.EvaluativeIndependence`.

All declarations depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`),
with `0` `sorry`/`admit`, `0` `private`/`lemma`/`class`, and `0` disallowed market terms.
-/

namespace SymbolicFlow

open Becoming
open Becoming.EndogenousHeadroomDP
open OperationalSpace.Willems
open ConstructiveSynthesis.APS
open ConstructiveSynthesis.ReflectiveCapture

/-! ## 1. Trust-Flow Self-Generation vs. Extractive Symbolic Hijack (`APS` Join) -/

/-- Effective temptation for unilateral symbolic hijacking when write-access separation / residual
pass-through couples fraction `α` of shared trust-erosion burden `trustLoss` back into selection. -/
noncomputable def effectiveHijackTemptation (g trustLoss α : ℝ) : ℝ :=
  g - α * trustLoss

/-- Two-party repeated symbolic-organization game specification with discount `δ ∈ (0, 1)`,
monitoring noise `γ ∈ [0, 1)`, hijack temptation `g > 0`, shared trust loss `trustLoss > 0`,
and collapse penalty `l ≥ g`. -/
structure SymbolicOrgGame where
  δ : ℝ
  hδ0 : 0 < δ
  hδ1 : δ < 1
  γ : ℝ
  hγ0 : 0 ≤ γ
  hγ1 : γ < 1
  g : ℝ
  hg : 0 < g
  trustLoss : ℝ
  hTrust : 0 < trustLoss
  l : ℝ
  hgl : g ≤ l

/-- Induced `GuardedCommons2Spec` under pass-through weight `α ≥ 0` when net temptation remains `> 0`. -/
noncomputable def SymbolicOrgGame.toGameSpec (S : SymbolicOrgGame) (α : ℝ)
    (hEffPos : 0 < effectiveHijackTemptation S.g S.trustLoss α) (hα0 : 0 ≤ α) :
    GuardedCommons2Spec where
  δ := S.δ
  hδ0 := S.hδ0
  hδ1 := S.hδ1
  γ := S.γ
  hγ0 := S.hγ0
  hγ1 := S.hγ1
  g := effectiveHijackTemptation S.g S.trustLoss α
  hg := hEffPos
  l := S.l
  hgl := by
    unfold effectiveHijackTemptation
    have hmul : 0 ≤ α * S.trustLoss := mul_nonneg hα0 (le_of_lt S.hTrust)
    linarith [S.hgl]

/-- **Write-Access Separation Strictly Lowers the Critical Patience Threshold (`gc2DeltaCrit`):**
Coupling `α > 0` of shared trust loss lowers `gc2DeltaCrit` strictly below the uncoupled hijack
threshold `gc2DeltaCrit g γ`. -/
theorem write_access_separation_lowers_trust_threshold {g trustLoss α γ : ℝ}
    (hTrust : 0 < trustLoss) (hα : 0 < α) (hγ : γ < 1)
    (hEffPos : 0 < effectiveHijackTemptation g trustLoss α) :
    gc2DeltaCrit (effectiveHijackTemptation g trustLoss α) γ < gc2DeltaCrit g γ := by
  unfold gc2DeltaCrit effectiveHijackTemptation
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hEffLt : g - α * trustLoss < g := by
    have hmul : 0 < α * trustLoss := mul_pos hα hTrust
    linarith
  have hEff0 : 0 < g - α * trustLoss := hEffPos
  have hd1 : 0 < g - α * trustLoss + 1 - γ := by linarith
  have hd2 : 0 < g + 1 - γ := by linarith
  rw [div_lt_div_iff₀ hd1 hd2]
  nlinarith

/-- **Trust-Flow Phase Flip under Write-Access Separation (`APS` join):**
On the exact same underlying symbolic organization `S`:
1. Under uncoupled proxy write-access (`α = 0`), if `δ * (1 - γ) < (1 - δ) * g`, honest
   trust-coupled flow is impossible in every PPE (`coop_impossible_below_threshold`).
2. Under write-access separation / residual pass-through (`α > 0`, `0 < g - α * trustLoss`), if
   `(1 - δ) * (g - α * trustLoss) ≤ δ * (1 - γ)`, honest symbolic flow self-generates without a
   guardian (`gc2CoopVec ∈ SelfGenSet`) with an explicit PPE strategy (`IsPublicPerfectEq`),
   while extractive collapse `(0, 0)` remains in `SelfGenSet` (Firewall 2). -/
theorem trust_flow_phase_flip_under_separation (S : SymbolicOrgGame) (α : ℝ)
    (hα : 0 < α)
    (hEffPos : 0 < effectiveHijackTemptation S.g S.trustLoss α)
    (hUncoupledFail : S.δ * (1 - S.γ) < (1 - S.δ) * S.g)
    (hSeparatedPass : (1 - S.δ) * effectiveHijackTemptation S.g S.trustLoss α ≤ S.δ * (1 - S.γ)) :
    let specUncoupled := S.toGameSpec 0 (by simpa [effectiveHijackTemptation] using S.hg) le_rfl
    let specSeparated := S.toGameSpec α hEffPos (le_of_lt hα)
    (∀ v ∈ SelfGenSet (gc2Game specUncoupled) 1, v.1 0 + v.1 1 < 2) ∧
    gc2CoopVec specUncoupled ∉ SelfGenSet (gc2Game specUncoupled) 1 ∧
    gc2DeltaCrit (effectiveHijackTemptation S.g S.trustLoss α) S.γ < gc2DeltaCrit S.g S.γ ∧
    gc2CoopVec specSeparated ∈ SelfGenSet (gc2Game specSeparated) 1 ∧
    (∃ σC VC, VC [] = gc2CoopVec specSeparated ∧ IsPublicPerfectEq (gc2Game specSeparated) σC VC) ∧
    gc2DefectVec specSeparated ∈ SelfGenSet (gc2Game specSeparated) 1 := by
  intro specUncoupled specSeparated
  have hNarrow : (∀ v ∈ SelfGenSet (gc2Game specUncoupled) 1, v.1 0 + v.1 1 < 2) ∧
      gc2CoopVec specUncoupled ∉ SelfGenSet (gc2Game specUncoupled) 1 :=
    coop_impossible_below_threshold specUncoupled
      (by simpa [specUncoupled, SymbolicOrgGame.toGameSpec, effectiveHijackTemptation] using hUncoupledFail)
  have hCritLt := write_access_separation_lowers_trust_threshold S.hTrust hα S.hγ1 hEffPos
  have hWideMem : gc2CoopVec specSeparated ∈ SelfGenSet (gc2Game specSeparated) 1 :=
    (coop_in_selfGenSet_iff specSeparated).mpr hSeparatedPass
  have hWidePPE := (mem_selfGenSet_iff_ppe (gc2Game specSeparated) (gc2CoopVec specSeparated)).mp hWideMem
  have hDefMem : gc2DefectVec specSeparated ∈ SelfGenSet (gc2Game specSeparated) 1 :=
    always_defect_in_selfGenSet specSeparated
  exact ⟨hNarrow.1, hNarrow.2, hCritLt, hWideMem, hWidePPE, hDefMem⟩

/-- **Full Pass-Through Eliminates One-Shot Hijack Temptation:**
When residual pass-through couples enough of the shared trust loss (`g < α * trustLoss`), even
a single-step unilateral symbolic hijack yields strictly less than honest cooperation. -/
theorem full_passthrough_eliminates_one_shot_hijack {g trustLoss α : ℝ}
    (hStrong : g < α * trustLoss) :
    1 + effectiveHijackTemptation g trustLoss α < 1 := by
  unfold effectiveHijackTemptation
  linarith

/-! ## 2. Affective Amplification vs. Reflective-Pause Damping (`Willems` Join) -/

/-- Effective symbolic-valence cross-feedback gain under raw affective sensitivity `k ≥ 0`
and reflective-pause / recalibration damping `μ ≥ 0`. -/
noncomputable def dampedSymbolicGain (k μ : ℝ) : ℝ :=
  k / (1 + μ)

theorem dampedSymbolicGain_nonneg {k μ : ℝ} (hk : 0 ≤ k) (hμ : 0 ≤ μ) :
    0 ≤ dampedSymbolicGain k μ := by
  unfold dampedSymbolicGain
  positivity

theorem dampedSymbolicGain_pos {k μ : ℝ} (hk : 0 < k) (hμ : 0 ≤ μ) :
    0 < dampedSymbolicGain k μ := by
  unfold dampedSymbolicGain
  positivity

theorem dampedSymbolicGain_zero (k : ℝ) : dampedSymbolicGain k 0 = k := by
  unfold dampedSymbolicGain
  norm_num

/-- **Affective Amplification vs. Reflective-Pause Damping Dichotomy (`Willems` small-gain join):**
For identical symbolic-valence cross-sensitivities `k₁, k₂ > 0` with `1 < k₁ * k₂`:
- at zero reflective-pause damping (`μ₁ = μ₂ = 0`), every nonzero affective perturbation escapes
  every finite positive-weighted bound in finitely many steps (`¬ Viability.Kernel`);
- with reflective-pause / recalibration damping `μ₁, μ₂ ≥ 0` satisfying
  `k₁ * k₂ ≤ (1 + μ₁) * (1 + μ₂)`, the exact same symbolic sensitivity becomes eternally viable
  inside `Becoming.Viability.Kernel`. -/
theorem affective_amplification_vs_reflective_pause_dichotomy
    {k₁ k₂ μ₁ μ₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hAmplify : 1 < k₁ * k₂)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hDamped : k₁ * k₂ ≤ (1 + μ₁) * (1 + μ₂))
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ≠ (0, 0)) (R : ℝ)
    (hx₀Bound : smallGainStorage (gainComp (dampedSymbolicGain k₁ μ₁))
      (gainComp (dampedSymbolicGain k₂ μ₂))
      (dampedSymbolicGain k₁ μ₁) (dampedSymbolicGain k₂ μ₂) x₀ ≤ R) :
    ((∃ n : Nat,
      Becoming.Reach (crossFeedbackProcess (gainComp (dampedSymbolicGain k₁ 0))
        (gainComp (dampedSymbolicGain k₂ 0)))
        x₀ ((gainLoopRun (dampedSymbolicGain k₁ 0) (dampedSymbolicGain k₂ 0) x₀).state (2 * n)) ∧
      R < 1 * (gainComp (dampedSymbolicGain k₁ 0)).storage
              ((gainLoopRun (dampedSymbolicGain k₁ 0) (dampedSymbolicGain k₂ 0) x₀).state (2 * n)).1 +
          smallGainWeight₂ (dampedSymbolicGain k₁ 0) (dampedSymbolicGain k₂ 0) *
            (gainComp (dampedSymbolicGain k₂ 0)).storage
              ((gainLoopRun (dampedSymbolicGain k₁ 0) (dampedSymbolicGain k₂ 0) x₀).state (2 * n)).2) ∧
     ¬ Becoming.Viability.Kernel
        (crossFeedbackProcess (gainComp (dampedSymbolicGain k₁ 0))
          (gainComp (dampedSymbolicGain k₂ 0)))
        (fun x => smallGainStorage (gainComp (dampedSymbolicGain k₁ 0))
          (gainComp (dampedSymbolicGain k₂ 0))
          (dampedSymbolicGain k₁ 0) (dampedSymbolicGain k₂ 0) x ≤ R) x₀) ∧
    Becoming.Viability.Kernel
      (crossFeedbackProcess (gainComp (dampedSymbolicGain k₁ μ₁))
        (gainComp (dampedSymbolicGain k₂ μ₂)))
      (fun x => smallGainStorage (gainComp (dampedSymbolicGain k₁ μ₁))
        (gainComp (dampedSymbolicGain k₂ μ₂))
        (dampedSymbolicGain k₁ μ₁) (dampedSymbolicGain k₂ μ₂) x ≤ R) x₀ := by
  have hEsc0 : 1 < dampedSymbolicGain k₁ 0 * dampedSymbolicGain k₂ 0 := by
    rw [dampedSymbolicGain_zero, dampedSymbolicGain_zero]
    exact hAmplify
  have hUndamped := small_gain_gt_one_escapes_parametric
    (dampedSymbolicGain_pos hk₁ le_rfl) (dampedSymbolicGain_pos hk₂ le_rfl)
    hEsc0 hx₀ zero_lt_one (smallGainWeight₂_pos (dampedSymbolicGain k₁ 0) (dampedSymbolicGain k₂ 0)) R
  have hProdLe : dampedSymbolicGain k₁ μ₁ * dampedSymbolicGain k₂ μ₂ ≤ 1 := by
    unfold dampedSymbolicGain
    have hden : 0 < (1 + μ₁) * (1 + μ₂) := by positivity
    rw [div_mul_div_comm, div_le_one hden]
    exact hDamped
  have hKern := quadratic_small_gain_certifies_kernel
    (gainComp (dampedSymbolicGain k₁ μ₁)) (gainComp (dampedSymbolicGain k₂ μ₂))
    (dampedSymbolicGain k₁ μ₁) (dampedSymbolicGain k₂ μ₂) R
    (dampedSymbolicGain_nonneg (le_of_lt hk₁) hμ₁)
    (dampedSymbolicGain_nonneg (le_of_lt hk₂) hμ₂)
    hProdLe (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun _ h => h) hx₀Bound
  refine ⟨⟨hUndamped.1, ?_⟩, hKern⟩
  simpa [smallGainStorage] using hUndamped.2

/-! ## 3. Unified Five-Pillar Synthesis -/

/-- **Unified Synthesis of Live Duality, Trust Flow, Symbolic Hijacking, Echo-Chamber Drift & Dual-Path Recalibration:**
Joins all five pillars and Firewall 2 in one theorem by proof term:
1. *(Live Duality Cone)* `live_duality_cone_witness` (`3 ≤ 4`, `1 < 2 < 3`);
2. *(Trust Flow vs. Proxy Hijack)* under uncoupled proxy write-access (`α = 0`) cooperation fails
   every PPE, whereas under write-access separation (`α > 0`) trust-coupled flow self-generates
   (`gc2CoopVec ∈ SelfGenSet`);
3. *(Double Hijack Collapse & Affective Runaway)* `symbolic_hijack_double_collapse_witness` +
   un-damped affective runaway (`¬ Viability.Kernel`);
4. *(Echo-Chamber Drift vs. Dual-Path Rescue & Reflective-Pause Damping)* `benevolent_echo_chamber_drain_witness`
   + competing-clocks rescue on `sharedFacadePlant` + damped `Viability.Kernel`;
5. *(Firewall 2)* coexistence of cooperation and breakdown in `SelfGenSet` plus `coexistence_preserves_not_entails`
   and `symbolic_flow_firewall_concrete_witness`. -/
theorem symbolic_flow_unified_synthesis
    (S : SymbolicOrgGame) (α : ℝ) (hα : 0 < α)
    (hEffPos : 0 < effectiveHijackTemptation S.g S.trustLoss α)
    (hUncoupledFail : S.δ * (1 - S.γ) < (1 - S.δ) * S.g)
    (hSeparatedPass : (1 - S.δ) * effectiveHijackTemptation S.g S.trustLoss α ≤ S.δ * (1 - S.γ))
    {k₁ k₂ μ₁ μ₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hAmplify : 1 < k₁ * k₂)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hDamped : k₁ * k₂ ≤ (1 + μ₁) * (1 + μ₂))
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ≠ (0, 0)) (R : ℝ)
    (hx₀Bound : smallGainStorage (gainComp (dampedSymbolicGain k₁ μ₁))
      (gainComp (dampedSymbolicGain k₂ μ₂))
      (dampedSymbolicGain k₁ μ₁) (dampedSymbolicGain k₂ μ₂) x₀ ≤ R) :
    let specUncoupled := S.toGameSpec 0 (by simpa [effectiveHijackTemptation] using S.hg) le_rfl
    let specSeparated := S.toGameSpec α hEffPos (le_of_lt hα)
    (extAdd (.fin 1) (GenerativeViability.worstTotalBurden
        GenerativeViability.xs3 GenerativeViability.acts2 GenerativeViability.c1Debit
        GenerativeViability.c1Iface (c1SymbolicInterface.toPartition () 2)) = .fin 3) ∧
    (gc2CoopVec specUncoupled ∉ SelfGenSet (gc2Game specUncoupled) 1 ∧
     gc2CoopVec specSeparated ∈ SelfGenSet (gc2Game specSeparated) 1) ∧
    ((∀ k, (activeSelfBlindingLoop.run (2, 3) fullObs 1 (3 + k)).state.2 = 0) ∧
     ¬ Becoming.Viability.Kernel
        (crossFeedbackProcess (gainComp (dampedSymbolicGain k₁ 0))
          (gainComp (dampedSymbolicGain k₂ 0)))
        (fun x => smallGainStorage (gainComp (dampedSymbolicGain k₁ 0))
          (gainComp (dampedSymbolicGain k₂ 0))
          (dampedSymbolicGain k₁ 0) (dampedSymbolicGain k₂ 0) x ≤ R) x₀) ∧
    ((∀ t, 1 ≤ (SeamLoop.monitorControlledOrbit SeamLoop.sharedFacadePlant (fun s => s.sub)
        (PremiseRecognition.stepViolationMonitor 1) (PerformativeRecognition.initPlant 6) t).1.sub) ∧
     Becoming.Viability.Kernel
       (crossFeedbackProcess (gainComp (dampedSymbolicGain k₁ μ₁))
         (gainComp (dampedSymbolicGain k₂ μ₂)))
       (fun x => smallGainStorage (gainComp (dampedSymbolicGain k₁ μ₁))
         (gainComp (dampedSymbolicGain k₂ μ₂))
         (dampedSymbolicGain k₁ μ₁) (dampedSymbolicGain k₂ μ₂) x ≤ R) x₀) ∧
    (let law : GuardedCommons2Spec → (Fin 2 → ℝ) → Prop :=
      fun Q _ => gc2CoopVec Q ∈ SelfGenSet (gc2Game Q) 1 ∧
                 gc2DefectVec Q ∈ SelfGenSet (gc2Game Q) 1
     Becoming.EvaluativeIndependence.Independent law ∧
     ¬ (∀ Q v, law Q v →
         (∃ hv, (⟨v, hv⟩ : BoxVec 2 (gc2Game Q).bound) ∈ SelfGenSet (gc2Game Q) 1) →
         v = fun _ => 1) ∧
     ¬ (∀ sys v,
         (fun s : DualPathSymbolicSystem => s.clocks.τ_detect + s.clocks.τ_switch <
           min s.clocks.τ_deplete (min s.clocks.τ_lockout s.clocks.τ_self_blind)) sys →
         v = true)) := by
  intro specUncoupled specSeparated
  have hCone := live_duality_cone_witness
  have hPhase := trust_flow_phase_flip_under_separation S α hα hEffPos hUncoupledFail hSeparatedPass
  have hHijack := symbolic_hijack_double_collapse_witness
  have hWillems := affective_amplification_vs_reflective_pause_dichotomy
    hk₁ hk₂ hAmplify hμ₁ hμ₂ hDamped hx₀ R hx₀Bound
  have hRescue := SeamLoop.recognition_backedge_witness.1.2.2
  have hFireAPS := coexistence_preserves_not_entails specSeparated hSeparatedPass
  have hFireCore := symbolic_flow_firewall_concrete_witness
  exact ⟨hCone.2.2.2.2.2,
    ⟨hPhase.2.1, hPhase.2.2.2.1⟩,
    ⟨hHijack.2.2.2.1, hWillems.1.2⟩,
    ⟨hRescue, hWillems.2⟩,
    ⟨hFireAPS.2.2.2.1, hFireAPS.2.2.2.2.1, hFireCore.2.2⟩⟩

/-- **Inhabited Concrete `SymbolicOrgGame` Phase-Flip Witness:**
Proves `SymbolicOrgGame` is inhabited (`δ = 1/2, γ = 1/4, g = 1, trustLoss = 1, l = 1`) and
realizes `trust_flow_phase_flip_under_separation` at `α = 1/2`: uncoupled cooperation fails (`3/8 < 1/2`),
separated flow enters `SelfGenSet` with an explicit PPE (`1/4 ≤ 3/8`), and defect stays in `SelfGenSet`. -/
theorem symbolicOrgGame_concrete_phase_flip_witness :
    let S : SymbolicOrgGame :=
      { δ := 1 / 2, hδ0 := by norm_num, hδ1 := by norm_num,
        γ := 1 / 4, hγ0 := by norm_num, hγ1 := by norm_num,
        g := 1, hg := by norm_num,
        trustLoss := 1, hTrust := by norm_num,
        l := 1, hgl := by norm_num }
    let specUncoupled := S.toGameSpec 0 (by unfold effectiveHijackTemptation; norm_num) le_rfl
    let specSeparated := S.toGameSpec (1 / 2) (by unfold effectiveHijackTemptation; norm_num) (by norm_num)
    gc2CoopVec specUncoupled ∉ SelfGenSet (gc2Game specUncoupled) 1 ∧
    gc2CoopVec specSeparated ∈ SelfGenSet (gc2Game specSeparated) 1 ∧
    (∃ σC VC, VC [] = gc2CoopVec specSeparated ∧ IsPublicPerfectEq (gc2Game specSeparated) σC VC) ∧
    gc2DefectVec specSeparated ∈ SelfGenSet (gc2Game specSeparated) 1 := by
  intro S specUncoupled specSeparated
  have h := trust_flow_phase_flip_under_separation S (1 / 2) (by norm_num)
    (by unfold effectiveHijackTemptation; norm_num) (by norm_num) (by unfold effectiveHijackTemptation; norm_num)
  exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

end SymbolicFlow
