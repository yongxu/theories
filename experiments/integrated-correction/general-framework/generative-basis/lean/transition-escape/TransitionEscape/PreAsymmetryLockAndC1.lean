import OpenFrontier.AsymmetricZhige
import OverlappingBoundaries.StoppingConflictCore
import OverlappingBoundaries.StoppingConflictDynamics
import Becoming.EvaluativeIndependence
import TransitionEscape.SeedbedAntiCapture
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Pre-Asymmetry Custodial Lock, 2-of-3 Quorum Resilience & Orthogonal `c₁` (`LivingCoexistence.PreAsymmetryLockAndC1`)

Phase 1 (`L2`, Mathlib standard axioms `propext`, `Classical.choice`, `Quot.sound`).
Companions `experiments/asymmetric-zhige-lab/` (`EXP-2`) and `OpenFrontier.AsymmetricZhige`.

Structural results:
1. `preAsymmetryCustodyHorizon` & `pre_asymmetry_custody_strictly_widens_horizon`: pre-asymmetry
   co-custodial commitment `(θ_cust * s_custody)` strictly extends `asymmetryHorizon` by
   `(θ_cust * s_custody) / g₀` (`EXP-2` `Z3 -> Z6`).
2. `quorum_two_of_three_survives_single_defection`: 2-of-3 quorum resilience tolerates 1 defection
   while failing cleanly at 2 captured stewards, contrasting with fragile 3-of-3 unanimity (`EXP-2` `Z4`/`Z6`/`Z7`).
3. `fake_relabel_c1_leaves_temptation_unchanged` & `orthogonal_c1_reopens_zhige_threshold`: relabeling
   zero new coordinate dividend (`c₁Bonus = 0`) leaves effective temptation and reopening threshold
   unchanged (`EXP-2` `Z5`), whereas genuine `c₁Bonus > 0` lowers `zhigeReopenDeltaCrit` and restores
   forgiving coexistence inside `SelfGenSet` (`EXP-2` `Z6`).
4. `above_custodial_horizon_not_entails_weak_survival`: above the custodial horizon
   `preAsymmetryCustodyHorizon ... < Λ`, predation gain stays strictly positive and purely mechanical
   premises cannot entail weak-party preservation (`EXP-2` `Z7` + `独 ⊭`).
-/

namespace LivingCoexistence

/-- Custodial extension of the critical power-ratio horizon under pre-asymmetry co-custody
`s_custody` coupled at weight `θ_cust`. -/
noncomputable def preAsymmetryCustodyHorizon (cap s_dep s_custody g₀ θ_dep θ_cust : ℝ) : ℝ :=
  OpenFrontier.AsymmetricZhige.asymmetryHorizon (cap + θ_cust * s_custody) s_dep g₀ θ_dep

/-- Strictly positive pre-asymmetry co-custody widens `asymmetryHorizon` by `(θ_cust * s_custody) / g₀`
(`EXP-2` `Z3 -> Z6`). -/
theorem pre_asymmetry_custody_strictly_widens_horizon
    {cap s_dep s_custody g₀ θ_dep θ_cust : ℝ}
    (hg₀ : 0 < g₀) (hθ : 0 < θ_cust) (hs : 0 < s_custody) :
    OpenFrontier.AsymmetricZhige.asymmetryHorizon cap s_dep g₀ θ_dep <
      preAsymmetryCustodyHorizon cap s_dep s_custody g₀ θ_dep θ_cust ∧
    preAsymmetryCustodyHorizon cap s_dep s_custody g₀ θ_dep θ_cust =
      OpenFrontier.AsymmetricZhige.asymmetryHorizon cap s_dep g₀ θ_dep +
        (θ_cust * s_custody) / g₀ := by
  unfold preAsymmetryCustodyHorizon OpenFrontier.AsymmetricZhige.asymmetryHorizon
  have hTerm : 0 < θ_cust * s_custody := mul_pos hθ hs
  have hFrac : 0 < (θ_cust * s_custody) / g₀ := div_pos hTerm hg₀
  have hEq :
      (cap + θ_cust * s_custody + θ_dep * s_dep) / g₀ =
        (cap + θ_dep * s_dep) / g₀ + (θ_cust * s_custody) / g₀ := by
    ring
  rw [hEq]
  exact ⟨lt_add_of_pos_right _ hFrac, rfl⟩

/-- Arithmetic 2-of-3 quorum resilience boundary: 2-of-3 survives a single bribed steward
(`3 - 1`), whereas 3-of-3 unanimity fails at 1 defection and 2-of-3 fails once 2 stewards defect
(`EXP-2` `Z4`/`Z6`/`Z7`). -/
theorem quorum_two_of_three_survives_single_defection
    (active : Nat) (hSingleDefect : active = 3 - 1) :
    2 ≤ active ∧ ¬ (3 ≤ 3 - 1) ∧ ¬ (2 ≤ 3 - 2) := by
  omega

/-- Pure relabeling without real orthogonal `c₁` dividend (`c₁Bonus = 0`) leaves both effective
temptation and `zhigeReopenDeltaCrit` invariant (`EXP-2` `Z5`). -/
theorem fake_relabel_c1_leaves_temptation_unchanged
    (g α γ : ℝ) :
    OpenFrontier.AsymmetricZhige.c1WidenedTemptation g 0 α = g ∧
    OverlappingBoundaries.zhigeReopenDeltaCrit
      (OpenFrontier.AsymmetricZhige.c1WidenedTemptation g 0 α) γ =
      OverlappingBoundaries.zhigeReopenDeltaCrit g γ := by
  have hg : OpenFrontier.AsymmetricZhige.c1WidenedTemptation g 0 α = g := by
    unfold OpenFrontier.AsymmetricZhige.c1WidenedTemptation
      OverlappingBoundaries.effectiveTemptation
    ring
  exact ⟨hg, by rw [hg]⟩

/-- Genuine orthogonal `c₁` expansion (`c₁Bonus > 0`, `α > 0`) lowers `zhigeReopenDeltaCrit` and
places the cooperative vector inside `SelfGenSet` even where the narrow framing fails (`EXP-2` `Z6`). -/
theorem orthogonal_c1_reopens_zhige_threshold
    (W : OverlappingBoundaries.WholeSituationSpec) (c₁Bonus α : ℝ)
    (hc₁ : 0 < c₁Bonus) (hα : 0 < α)
    (hEffPos : 0 < OpenFrontier.AsymmetricZhige.c1WidenedTemptation W.g c₁Bonus α)
    (hNarrowFail : W.δ * (1 - W.γ) < (1 - W.δ) * W.g)
    (hWideReopen : OpenFrontier.AsymmetricZhige.c1WidenedTemptation W.g c₁Bonus α ≤ W.δ * (1 - W.γ)) :
    let g_wide := OpenFrontier.AsymmetricZhige.c1WidenedTemptation W.g c₁Bonus α
    let specNarrow : ConstructiveSynthesis.APS.GuardedCommons2Spec :=
      { δ := W.δ, hδ0 := W.hδ0, hδ1 := W.hδ1, γ := W.γ, hγ0 := W.hγ0, hγ1 := W.hγ1,
        g := W.g, hg := W.hg, l := W.l, hgl := W.hgl }
    let specWide : ConstructiveSynthesis.APS.GuardedCommons2Spec :=
      { δ := W.δ, hδ0 := W.hδ0, hδ1 := W.hδ1, γ := W.γ, hγ0 := W.hγ0, hγ1 := W.hγ1,
        g := g_wide, hg := hEffPos, l := W.l,
        hgl := by
          change OpenFrontier.AsymmetricZhige.c1WidenedTemptation W.g c₁Bonus α ≤ W.l
          unfold OpenFrontier.AsymmetricZhige.c1WidenedTemptation
            OverlappingBoundaries.effectiveTemptation
          have hmul : 0 ≤ α * c₁Bonus := mul_nonneg (le_of_lt hα) (le_of_lt hc₁)
          linarith [W.hgl, hmul] }
    OverlappingBoundaries.zhigeReopenDeltaCrit g_wide W.γ <
      OverlappingBoundaries.zhigeReopenDeltaCrit W.g W.γ ∧
    ConstructiveSynthesis.APS.gc2CoopVec specNarrow ∉
      ConstructiveSynthesis.APS.SelfGenSet (ConstructiveSynthesis.APS.gc2Game specNarrow) 1 ∧
    ConstructiveSynthesis.APS.gc2CoopVec specWide ∈
      ConstructiveSynthesis.APS.SelfGenSet (ConstructiveSynthesis.APS.gc2Game specWide) 1 := by
  obtain ⟨hCritLt, _, _, _, _, hNarrowOut, hWideCoop, _⟩ :=
    OpenFrontier.AsymmetricZhige.c1_widening_lowers_zhige_reopen_threshold
      W c₁Bonus α hc₁ hα hEffPos hNarrowFail hWideReopen
  exact ⟨hCritLt, hNarrowOut, hWideCoop⟩

/-- Mechanical ceiling (`EXP-2` `Z7` + `独 ⊭`): once power ratio `Λ` exceeds
`preAsymmetryCustodyHorizon`, net predation gain stays strictly positive across all pushback
levels and parameter-independent dynamical laws cannot entail weak-party survival `Target`. -/
theorem above_custodial_horizon_not_entails_weak_survival
    {cap τ k g₀ s_dep s_custody Λ θ_dep θ_cust : ℝ}
    (hcap : 0 ≤ cap) (hθ : 0 ≤ θ_cust) (hs_cust : 0 ≤ s_custody)
    (hg₀ : 0 < g₀) (hs : 0 < s_dep)
    (hAboveCustody : preAsymmetryCustodyHorizon cap s_dep s_custody g₀ θ_dep θ_cust < Λ)
    (floor R₀ Y dBase dPred cPred : Nat)
    (hFloorPos : 0 < floor) (hPredOver : Y + cPred < dBase + dPred)
    (mOut : Becoming.EvaluativeIndependence.ScopeContinuationModel)
    (hOutlay : 0 < mOut.downstreamSupport) (hNoRet : mOut.feedbackSupport = 0)
    {Pos : Type} [Nonempty Pos] {l : Nat → Becoming.Clearing.Place → Nat}
    (without : Becoming.Clearing.flow.WithheldLevels Becoming.Clearing.clearerPart Becoming.Clearing.web l)
    {D V : Type} (law : D → V → Prop) (hInd : Becoming.EvaluativeIndependence.Independent law)
    (Target : D → V → Prop) {d : D} {v v₀ : V}
    (hHolds : law d v) (hCounter : ¬ Target d v₀) :
    (∀ x : ℝ,
      0 < OpenFrontier.AsymmetricZhige.netPredationGain
        (cap + θ_cust * s_custody) τ k g₀ s_dep Λ θ_dep x) ∧
    ¬ (∀ d' v', law d' v' → Target d' v') := by
  have hCapCust : 0 ≤ cap + θ_cust * s_custody :=
    add_nonneg hcap (mul_nonneg hθ hs_cust)
  obtain ⟨hGainPos, _, _, _, _, hNotEntails, _⟩ :=
    OpenFrontier.AsymmetricZhige.radical_asymmetry_exhausts_mechanics_hits_firewall2
      (cap := cap + θ_cust * s_custody) (τ := τ) (k := k)
      hCapCust hg₀ hs hAboveCustody
      floor R₀ Y dBase dPred cPred hFloorPos hPredOver
      mOut hOutlay hNoRet (Pos := Pos) (l := l) without law hInd Target hHolds hCounter
  exact ⟨hGainPos, hNotEntails⟩

/-- Root summary joining preserved `OpenFuture` under `zhigeReopeningProcess` with strictly widened
pre-asymmetry custodial deterrence horizon (`≤ 2` conjuncts). -/
theorem living_coexistence_open_future_and_custodial_horizon
    {cap s_dep s_custody g₀ θ_dep θ_cust : ℝ}
    (hg₀ : 0 < g₀) (hθ : 0 < θ_cust) (hs : 0 < s_custody) :
    ConstructiveSynthesis.ReflectiveCapture.OpenFuture
      OverlappingBoundaries.zhigeReopeningProcess OverlappingBoundaries.peaceTarget .peace ∧
    OpenFrontier.AsymmetricZhige.asymmetryHorizon cap s_dep g₀ θ_dep <
      preAsymmetryCustodyHorizon cap s_dep s_custody g₀ θ_dep θ_cust := by
  exact ⟨OverlappingBoundaries.zhigeReopening_preserves_openFuture,
    (pre_asymmetry_custody_strictly_widens_horizon hg₀ hθ hs).1⟩

end LivingCoexistence
