import OverlappingBoundaries.DynamicsAndRegimes

/-!
# Symbolic Flow Compatibility Re-Export (`SymbolicFlow.Dynamics`)

Deprecated compatibility shim forwarding `effectiveHijackTemptation`, `SymbolicOrgGame`,
`write_access_separation_lowers_trust_threshold`, `trust_flow_phase_flip_under_separation`,
`dampedSymbolicGain`, and `affective_amplification_vs_reflective_pause_dichotomy` to
`OverlappingBoundaries.DynamicsAndRegimes` for downstream consumers (`FrontierB.TrustWriteSeparation`
and `SymbolicFlow.Tripartite`).

Scope & Limitations: Compatibility re-export only (no new theorems beyond `OverlappingBoundaries`);
scheduled for full retirement once downstream imports repoint to `OverlappingBoundaries.DynamicsAndRegimes`.
-/

namespace SymbolicFlow

open Becoming
open OperationalSpace.Willems
open ConstructiveSynthesis.APS
open OverlappingBoundaries

noncomputable def effectiveHijackTemptation (g trustLoss α : ℝ) : ℝ :=
  g - α * trustLoss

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

noncomputable def SymbolicOrgGame.toWholeSituation (S : SymbolicOrgGame) :
    OverlappingBoundaries.WholeSituationSpec where
  δ := S.δ
  hδ0 := S.hδ0
  hδ1 := S.hδ1
  γ := S.γ
  hγ0 := S.hγ0
  hγ1 := S.hγ1
  g := S.g
  hg := S.hg
  fightBurden := S.trustLoss
  hFight := S.hTrust
  l := S.l
  hgl := S.hgl

noncomputable def SymbolicOrgGame.toGameSpec (S : SymbolicOrgGame) (α : ℝ)
    (hEffPos : 0 < effectiveHijackTemptation S.g S.trustLoss α) (hα0 : 0 ≤ α) :
    GuardedCommons2Spec :=
  S.toWholeSituation.toGameSpec α hEffPos hα0

theorem write_access_separation_lowers_trust_threshold {g trustLoss α γ : ℝ}
    (hTrust : 0 < trustLoss) (hα : 0 < α) (hγ : γ < 1)
    (hEffPos : 0 < effectiveHijackTemptation g trustLoss α) :
    gc2DeltaCrit (effectiveHijackTemptation g trustLoss α) γ < gc2DeltaCrit g γ :=
  OverlappingBoundaries.wider_passthrough_lowers_deltaCrit hTrust hα hγ hEffPos

theorem trust_flow_phase_flip_under_separation (S : SymbolicOrgGame) (α : ℝ)
    (hα : 0 < α)
    (hEffPos : 0 < effectiveHijackTemptation S.g S.trustLoss α)
    (hUncoupledFail : S.δ * (1 - S.γ) < (1 - S.δ) * S.g)
    (hSeparatedPass : (1 - S.δ) * effectiveHijackTemptation S.g S.trustLoss α ≤ S.δ * (1 - S.γ)) :
    let specUncoupled := S.toGameSpec 0 (by simpa [effectiveHijackTemptation, effectiveTemptation] using S.hg) le_rfl
    let specSeparated := S.toGameSpec α hEffPos (le_of_lt hα)
    (∀ v ∈ SelfGenSet (gc2Game specUncoupled) 1, v.1 0 + v.1 1 < 2) ∧
    gc2CoopVec specUncoupled ∉ SelfGenSet (gc2Game specUncoupled) 1 ∧
    gc2DeltaCrit (effectiveHijackTemptation S.g S.trustLoss α) S.γ < gc2DeltaCrit S.g S.γ ∧
    gc2CoopVec specSeparated ∈ SelfGenSet (gc2Game specSeparated) 1 ∧
    (∃ σC VC, VC [] = gc2CoopVec specSeparated ∧ IsPublicPerfectEq (gc2Game specSeparated) σC VC) ∧
    gc2DefectVec specSeparated ∈ SelfGenSet (gc2Game specSeparated) 1 :=
  OverlappingBoundaries.wider_coupling_flips_cooperation_threshold
    S.toWholeSituation α hα hEffPos hUncoupledFail hSeparatedPass

noncomputable abbrev dampedSymbolicGain (k μ : ℝ) : ℝ :=
  OverlappingBoundaries.effectiveGain k μ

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
  have hEsc0 : 1 < effectiveGain k₁ 0 * effectiveGain k₂ 0 := by
    rw [effectiveGain_zero_friction, effectiveGain_zero_friction]
    exact hAmplify
  have hUndamped := overlap_pushback_undamped_escapes hk₁ hk₂ le_rfl le_rfl hEsc0 hx₀
    zero_lt_one (smallGainWeight₂_pos (effectiveGain k₁ 0) (effectiveGain k₂ 0)) R
  have hFric := friction_flips_identical_sensitivity_from_escalation_to_viability
    hk₁ hk₂ hAmplify hμ₁ hμ₂ hDamped hx₀ R hx₀Bound
  exact ⟨⟨hUndamped.1, hFric.1⟩, hFric.2⟩

end SymbolicFlow
