import OverlappingBoundaries.StoppingConflictCore
import OverlappingBoundaries.StoppingConflictDynamics
import ResourceSpectrum.AsymptoticSpectrum
import ResourceSpectrum.SharedObservationGeometry
import ConstructiveSynthesis.WaldChernoffDetection
import Becoming.EvaluativeIndependence
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Noisy Anti-Spoofing Legible 止戈, Endogenous `c₁` Discovery, & Radical-Asymmetry Horizon (`OpenFrontier.AsymmetricZhige`, OF6)

2 December 2026 (`OpenFrontier`, Open Question 6). Formalizes three structural results on the
transition from defensive coexistence (**止戈**) under noise to the radical-asymmetry Firewall-2
horizon, strictly joining `OverlappingBoundaries.{StoppingConflictCore,StoppingConflictDynamics}`,
`ResourceSpectrum.{AsymptoticSpectrum,SharedObservationGeometry}`,
`ConstructiveSynthesis.WaldChernoffDetection`, and `Becoming.EvaluativeIndependence`:

1. **Anti-Spoofing Conversion Delay vs. Noisy Detection Clock (`architectural_legibility_beats_spoofing_clock`, `dual_use_spoofing_indistinguishability_wall`):**
   - Bundles the joint sufficient premises from `ConstructiveSynthesis.WaldChernoff.{wald_chernoff_lower_bound,stochastic_competing_clocks_necessary,stochastic_competing_clocks_impossibility,zero_maxActionKL_forces_blindness}`
     and `OverlappingBoundaries.{security_dilemma_indistinguishability_and_legible_defense,deescalation_via_inhibitory_hold_and_revocable_offramp}`:
     given `hClockBeats` (`expectedStop P₁ test [] T + τ_react < T_conv`) AND the wide-observation
     closure / separator hypotheses (`hWideClosed`, `hWaitRefute`, inhibitory/off-ramp premises),
     we obtain positive lead time past the Wald–Chernoff clock, separation of `pDef` vs `pAtk`
     under `AgreeWide` with hidden autonomous interior (`ExtHide` in `Viability.Kernel`), and
     viable inhibitory hold + revocable off-ramps (`OpenFuture`).
   - Converse walls (`dual_use_spoofing_indistinguishability_wall`): when `T_conv` falls at or
     below the Wald–Chernoff clock + reaction latency, no sequential test achieves `(αBar, βBar)`
     before conversion completes; and when dual-use spoofing drives `maxActionKL = 0` or merges
     `pDef`/`pAtk` under `AgreeCoarse`, observational legibility collapses (`α_T + β_T = 1` and no
     `AgreeCoarse`-closed certificate is both sound and complete).

2. **Supplied `c₁` Resource Widening & Positive-Sum Cooperative Branch (`endogenous_c1_discovery_flips_zerosum_to_positive_sum`, `c1_widening_lowers_zhige_reopen_threshold`):**
   - Joins `ResourceSpectrum.{AsymptoticSpectrum,SharedObservationGeometry}` (`finNatResourceOrder 2`,
     `strassen_fritz_strict_comparison`, `SharedLabelSystem.gluing`, `spectralReduction_sublevel_certifies_kernel`)
     with `OverlappingBoundaries` (`widening_boundary_resolves_rival_overlap`,
     `saturated_zhige_pushback_deters_predator_and_bounds_mutual_loop`, `forgiving_zhige_reopening_in_selfGenSet`).
   - Evaluates a supplied resource widening from `[cap false, 0]` to `[cap false + 1, c₁Nat + 1]`
     (strictly increasing both coordinates for strict spectral comparison via `strassen_fritz_strict_comparison`),
     pairs nonnegative shared-draw gluing surplus and `SpectralPoint` viability preservation with
     `widenedOverlapAccess` feasibility and positive-sum `gc2CoopVec`/`zhigeHoldVec` `SelfGenSet` equilibria,
     and quantifies how a supplied `c₁Bonus > 0` satisfying `hWideReopen` lowers `zhigeReopenDeltaCrit`.

3. **Radical-Asymmetry Horizon & Firewall 2 Limit (`interdependence_restores_deterrence_below_asymmetry_horizon`, `radical_asymmetry_exhausts_mechanics_hits_firewall2`):**
   - Parameterizes power ratio `Λ ≥ 1` and upstream substrate interdependence `θ_dep ∈ [0, 1]`,
     defining the critical power-ratio horizon `asymmetryHorizon cap s_dep g₀ θ_dep := (cap + θ_dep * s_dep) / g₀`.
   - Below `Λ_crit(θ_dep)`, saturated bounded pushback `zhigePush` + interdependence deters
     predation even where mechanical pushback `cap` alone fails (`cap < Λ * g₀`).
   - Strictly above `Λ_crit(θ_dep)` (including as `θ_dep → 0`), every bounded mechanical deterrent
     is strictly overwhelmed (`0 < netPredationGain`), unguarded `PredatorDrain` collapses below
     `floor` in finite steps, and via `Becoming.EvaluativeIndependence` and
     `asymmetric_power_coalition_complementarity_and_firewall`, bare dynamics cannot compel
     coexistence — making pre-asymmetry architectural lock-in or Stratum-3 `生生` orientation
     structurally indispensable.

All declarations are named and non-private, use zero `lemma`, `class`, `opaque`, `sorry`, `admit`,
`axiom`, `unsafe`, or `native_decide`, use zero disallowed market terms, and depend only on Lean's
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace OpenFrontier.AsymmetricZhige

open Becoming
open Becoming.EndogenousHeadroomDP
open Generative
open GenerativeViability
open ConstructiveSynthesis.APS
open ConstructiveSynthesis.ReflectiveCapture
open ConstructiveSynthesis.WaldChernoff
open OverlappingBoundaries
open OperationalSpace.Willems
open ResourceSpectrum.AsymptoticSpectrum
open ResourceSpectrum.SharedObservationGeometry

/-! ## Part 1: Anti-Spoofing Conversion Delay vs. Noisy Detection Clock -/

/-- **1a. Joint Sufficient Premises for Noisy Clock Margin, Wide Separation & Inhibitory Hold (`architectural_legibility_beats_spoofing_clock`):**
Bundles independent sufficient premises (`hClockBeats` AND wide separation / inhibitory /
off-ramp hypotheses `hWideClosed`, `hWaitRefute`): when conversion delay `T_conv` exceeds
`expectedStop P₁ test [] T` plus reaction latency `τ_react`:
1. *(Noisy Wald–Chernoff clock margin)*: the Wald–Chernoff information-theoretic lower bound
   `binaryKL (1 - βBar) αBar / maxActionKL P₁ P₀` is strictly positive, bounds `expectedStop`
   from below, leaves `binaryKL (1 - βBar) αBar / maxActionKL P₁ P₀ + τ_react < T_conv`, and
   provides strictly positive lead time `0 < T_conv - (expectedStop P₁ test [] T + τ_react)`.
2. *(Coarse security dilemma vs. supplied `AgreeWide` separation & autonomous hidden interior)*: no
   `AgreeCoarse`-closed certificate is both sound and complete, whereas under `hWideClosed` we have
   an exact closed separator (`¬ AgreeWide pDef pAtk`) while preserving hidden
   interior ports `ExtHide` inside `Viability.Kernel` forever.
3. *(Inhibitory hold `止` & revocable off-ramps)*: at the critical reserve `resCrit`, inhibitory
   hold `inhibitoryHoldStep fp` stays inside `Viability.Kernel` forever where reflexive
   retaliation `gatedSteerStep fp` crashes below `floor`, and revocable handoff preserves
   `OpenFuture` for lifted targets. -/
theorem architectural_legibility_beats_spoofing_clock
    {Act Obs : Type} [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀) (hKLpos : 0 < maxActionKL P₁ P₀)
    (test : SeqTest Act Obs) (T : ℕ)
    {αBar βBar τ_react T_conv : ℝ}
    (hα : alarmProb P₀ test [] T ≤ αBar)
    (hβ : 1 - alarmProb P₁ test [] T ≤ βBar)
    (hsum : αBar + βBar < 1)
    (hClockBeats : expectedStop P₁ test [] T + τ_react < T_conv)
    {Posture : Type} {AgreeCoarse AgreeWide : Posture → Posture → Prop}
    {IsDefensive : Posture → Prop}
    (hRefines : ∀ x y, AgreeWide x y → AgreeCoarse x y)
    {pDef pAtk : Posture} (hMerged : AgreeCoarse pDef pAtk)
    (hDef : IsDefensive pDef) (hNotDef : ¬ IsDefensive pAtk)
    (hWideClosed : Kernel.Modal.Closed AgreeWide IsDefensive)
    {S ObsC ObsOuter Dist Int ExtKeep ExtHide : Type}
    {C : OpenComposition.OpenComponent S ObsC Dist Int (Sum ExtKeep ExtHide)}
    {init : S}
    (c : OpenComposition.InterfaceContract C init)
    (G_hide : ExtHide → (ExtHide → Nat) → Nat)
    (wireObs : ObsOuter → (ExtHide → Nat) → ObsC)
    (tolOuter : ObsOuter × Bool → Dist → Prop)
    (warnOuter : ObsOuter → Prop)
    (x_crit_hide warnHide H_safe_hide x₀_hide : ExtHide → Nat)
    (tol_lifts : ∀ o xh al b d, tolOuter (o, al) d → c.tol (wireObs o xh, b) d)
    (G_hide_rises : ∀ k, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G_hide k))
    (wire_outer_warn : ∀ o xh, warnOuter o → c.warnObs (wireObs o xh))
    (wire_hide_warn : ∀ o xh, (∃ k, xh k < warnHide k) → c.warnObs (wireObs o xh))
    (hide_post_viable : ∀ k, x_crit_hide k ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G_hide H_safe_hide x_crit_hide k)
    (hide_post_budget : ∀ k, c.postBudgetExt (Sum.inr k) ≤ H_safe_hide k)
    (hide_warn_margin : ∀ k,
      x_crit_hide k + (c.maxLag + 1) * c.preCapExt (Sum.inr k) ≤ warnHide k)
    (hide_init_margin : ∀ k,
      x_crit_hide k + c.eta init * c.preCapExt (Sum.inr k) ≤ x₀_hide k)
    (fp : Becoming.PacedStock.ThreePhaseParams)
    (hFloor : 0 < fp.floor) (hLag : 2 ≤ fp.lag)
    (hHoldLt : fp.dHold < fp.dFast) (hSafe : fp.dSafe ≤ fp.renewSafe)
    {S' A' C' B' : Type} {P : Process S' A'} {Q : Process C' B'} (π : C' → S')
    {targets : (S' → Prop) → Prop} {s₀ : S'} {c₀ : C'}
    (hOpen : OpenFuture P targets s₀)
    (hRevocable : ∀ x, Reach Q c₀ x →
      ∃ x_ret, Reach Q x x_ret ∧
        Reach P s₀ (π x_ret) ∧
        ∀ u, Reach P (π x_ret) u → ∃ x_u, Reach Q x_ret x_u ∧ π x_u = u) :
    (0 < binaryKL (1 - βBar) αBar / maxActionKL P₁ P₀ ∧
      binaryKL (1 - βBar) αBar / maxActionKL P₁ P₀ ≤ expectedStop P₁ test [] T ∧
      binaryKL (1 - βBar) αBar / maxActionKL P₁ P₀ + τ_react < T_conv ∧
      0 < T_conv - (expectedStop P₁ test [] T + τ_react)) ∧
    ((∀ cert : Posture → Prop, Kernel.Modal.Closed AgreeCoarse cert →
        ¬ ((∀ p, IsDefensive p → cert p) ∧ (∀ p, cert p → IsDefensive p))) ∧
      (∃ cert : Posture → Prop, Kernel.Modal.Closed AgreeWide cert ∧ ∀ p, cert p ↔ IsDefensive p) ∧
      (¬ AgreeWide pDef pAtk) ∧
      Viability.Kernel
        (OpenComposition.OpenComponent.process (OpenComposition.OpenComponent.hide C G_hide wireObs) tolOuter)
        (fun p => ∀ k : ExtHide, x_crit_hide k ≤ p.2 k)
        (init, x₀_hide)) ∧
    ((let resCrit := fp.floor + (fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate))
      Viability.Kernel (flowProcess (inhibitoryHoldStep fp))
        (fun st => fp.floor ≤ st.res) (initFlowState fp resCrit) ∧
      (gatedSteerOrbit fp resCrit fp.lag).res < fp.floor ∧
      ¬ Viability.Kernel (flowProcess (gatedSteerStep fp))
          (fun st => fp.floor ≤ st.res) (initFlowState fp resCrit)) ∧
      OpenFuture Q (liftTargets π targets) c₀) := by
  have hLB := wald_chernoff_lower_bound P₁ P₀ hAC test T hα hβ hsum.le hKLpos
  have hNec := stochastic_competing_clocks_necessary P₁ P₀ hAC test T hα hβ hsum hKLpos hClockBeats
  have hLead : 0 < T_conv - (expectedStop P₁ test [] T + τ_react) := sub_pos.mpr hClockBeats
  have hSec := security_dilemma_indistinguishability_and_legible_defense
    hRefines hMerged hDef hNotDef hWideClosed c G_hide wireObs tolOuter warnOuter
    x_crit_hide warnHide H_safe_hide x₀_hide
    tol_lifts G_hide_rises wire_outer_warn wire_hide_warn hide_post_viable hide_post_budget
    hide_warn_margin hide_init_margin
  have hDeesc := deescalation_via_inhibitory_hold_and_revocable_offramp
    fp hFloor hLag hHoldLt hSafe π hOpen hRevocable
  exact ⟨⟨hNec.1, hLB, hNec.2, hLead⟩, hSec, hDeesc⟩

/-- **1b. Dual-Use Spoofing Indistinguishability Wall (`Wald–Chernoff` + `Kernel.Modal` converse):**
Sharp converse limit when conversion speed matches or outpaces noisy detection:
1. *(Clock-compression impossibility)*: whenever `T_conv ≤ binaryKL (1 - βBar) αBar / maxActionKL P₁ P₀ + τ_react`
   (including `τ_react = 0`, where `T_conv ≤ T_wc`), EVERY adaptive sequential test `test` at
   EVERY horizon `T` meeting `(αBar, βBar)` (`αBar + βBar < 1`) incurs
   `T_conv ≤ expectedStop P₁ test [] T + τ_react` — so a covert predator finishes retooling faster
   than reliable detection arrives.
2. *(Dual-use zero-KL / coarse indistinguishability collapse)*: whenever dual-use capability
   equalizes the observable channels (`maxActionKL P₁' P₀' = 0` under `ActionAbsCont`) and merges
   defensive and offensive postures under coarse observation (`AgreeCoarse pDef pAtk`), EVERY
   sequential test suffers `α_T + β_T = 1` (`alarmProb P₀' test' [] T' = alarmProb P₁' test' [] T'`),
   and NO `AgreeCoarse`-closed certificate can be both sound and complete for `IsDefensive`. -/
theorem dual_use_spoofing_indistinguishability_wall
    {Act Obs : Type} [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀)
    {αBar βBar τ_react T_conv : ℝ}
    (hsum : αBar + βBar < 1)
    (hKLpos : 0 < maxActionKL P₁ P₀)
    (hFastConv : T_conv ≤ binaryKL (1 - βBar) αBar / maxActionKL P₁ P₀ + τ_react)
    {Act' Obs' : Type} [Fintype Act'] [Nonempty Act'] [Fintype Obs']
    (P₁' P₀' : Act' → ObservationalFidelity.FinDist Obs')
    (hAC' : ActionAbsCont P₁' P₀')
    (hZeroKL : maxActionKL P₁' P₀' = 0)
    {Posture : Type} (AgreeCoarse : Posture → Posture → Prop) (IsDefensive : Posture → Prop)
    {pDef pAtk : Posture} (hMerged : AgreeCoarse pDef pAtk)
    (hDef : IsDefensive pDef) (hNotDef : ¬ IsDefensive pAtk) :
    (∀ (test : SeqTest Act Obs) (T : ℕ),
      alarmProb P₀ test [] T ≤ αBar →
      1 - alarmProb P₁ test [] T ≤ βBar →
      T_conv ≤ expectedStop P₁ test [] T + τ_react) ∧
    (∀ (test' : SeqTest Act' Obs') (T' : ℕ),
      alarmProb P₀' test' [] T' = alarmProb P₁' test' [] T' ∧
      alarmProb P₀' test' [] T' + (1 - alarmProb P₁' test' [] T') = 1) ∧
    (∀ cert : Posture → Prop, Kernel.Modal.Closed AgreeCoarse cert →
      ¬ ((∀ p, IsDefensive p → cert p) ∧ (∀ p, cert p → IsDefensive p))) :=
  ⟨stochastic_competing_clocks_impossibility P₁ P₀ hAC hsum hKLpos hFastConv,
   fun test' T' => zero_maxActionKL_forces_blindness P₁' P₀' hAC' hZeroKL test' T',
   fun cert hC => (Kernel.Modal.agree_refutes_closed_cert hMerged hDef hNotDef cert hC).2.2⟩

/-! ## Part 2: Endogenous `c₁` Non-Rival Dimension Discovery -/

/-- Effective temptation after subtracting a non-rival `c₁` cooperative dividend `c₁Bonus`
coupled at strength `α`. Matches `OverlappingBoundaries.effectiveTemptation`. -/
noncomputable def c1WidenedTemptation (g c₁Bonus α : ℝ) : ℝ :=
  effectiveTemptation g c₁Bonus α

/-- **2a. Endogenous `c₁` Discovery Flips Zero-Sum Conflict to Positive-Sum Joint Reserve
(`ResourceSpectrum` + `OverlappingBoundaries` + `StoppingConflictDynamics` join):**
1. *(Zero-sum / draining conflict on `c₀` alone)*: under `narrowOverlapAccess` with
   `cap false < need false + need true`, no division exists (`¬ ReachableProvision`,
   `¬ Nonempty (Division ...)`), and unguarded excess predation (`Y + cPred < dBase + dPred`)
   collapses `sharedOrbitUncond` below `floor` in finite steps.
2. *(Spectral comparison under `[cap false + 1, c₁Nat + 1]` widening via `ResourceSpectrum`)*:
   - On `finNatResourceOrder 2`, increasing both coordinates to `![cap false + 1, c₁Nat + 1]` lifts
     `![cap false, 0]` strictly across EVERY spectral point `f ∈ spectralSet (finNatResourceOrder 2)`
     and certifies `AsymptoticLe` via `strassen_fritz_strict_comparison`;
   - In any `SharedLabelSystem U`, overlapping shared observation `(A ∩ B).Nonempty` yields
     nonnegative shared-draw gluing surplus `0 ≤ S.sharedDraw A + S.sharedDraw B - S.sharedDraw (A ∪ B)`;
   - In any `ResourceOrder α` with `SpectralPoint R`, a `DiscreteDissipative` resource process
     satisfying `R.le (D.inRate u y) (D.outRate u y)` certifies eternal `Viability.Kernel`
     via `spectralReduction_sublevel_certifies_kernel`.
3. *(Flip to positive-sum joint reserve)*: under `widenedOverlapAccess` with
   `need false ≤ cap false` and `need false + need true ≤ cap false + cap true`, a constructive
   `Division` exists; `zhigeCoupledProcess` remains eternally inside `|p.1| ≤ cap₁ ∧ |p.2| ≤ cap₂`
   even when `1 < k₁ * k₂` (`saturated_zhige_pushback_deters_predator_and_bounds_mutual_loop`);
   and under `P.g ≤ P.δ * (1 - P.γ)`, BOTH `gc2CoopVec P` (positive-sum joint return `(1, 1)`,
   sum `2 > 0`) and `zhigeHoldVec P` (`(δ, δ) > 0`) lie in `SelfGenSet (gc2Game P) 1` with
   genuine PPEs (`forgiving_zhige_reopening_in_selfGenSet`). -/
theorem endogenous_c1_discovery_flips_zerosum_to_positive_sum
    (need cap : Bool → Nat)
    (hNarrowRival : cap false < need false + need true)
    (hA_fits : need false ≤ cap false)
    (hTotal_fits : need false + need true ≤ cap false + cap true)
    (c₁Nat : Nat)
    (floor R₀ Y dBase dPred cPred : Nat)
    (hFloorPos : 0 < floor) (hPredOver : Y + cPred < dBase + dPred)
    (mOut : EvaluativeIndependence.ScopeContinuationModel)
    (hOutlay : 0 < mOut.downstreamSupport) (hNoRet : mOut.feedbackSupport = 0)
    {U : Type*} [DecidableEq U] (S : SharedLabelSystem U)
    {A B : Finset U} (hOverlap : (A ∩ B).Nonempty)
    {αR : Type} {X Y' U' : Type}
    (R : ResourceOrder αR) (Φ : SpectralPoint R)
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative αR R.toMulOrderedScale X U' Y')
    (hStorPos : ∀ x, 0 < Φ.eval (D.storage x))
    (hDrawPos : ∀ u y, 0 < Φ.eval (D.inRate u y))
    (hSupPos : ∀ u y, 0 < Φ.eval (D.outRate u y))
    {Allowed : X → U' → Prop}
    (hNeutralC1 : ∀ x u, Allowed x u → R.le (D.inRate u (D.out x u)) (D.outRate u (D.out x u)))
    (Bound : ℝ) {guard : X → Prop}
    (hGuard : ∀ x, Real.log (Φ.eval (D.storage x)) ≤ Bound → guard x)
    {x₀R : X} (hx₀R : Real.log (Φ.eval (D.storage x₀R)) ≤ Bound)
    {cap₁ τ₁ k₁ cap₂ τ₂ k₂ : ℝ}
    (hcap₁ : 0 ≤ cap₁) (hcap₂ : 0 ≤ cap₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hEsc : 1 < k₁ * k₂)
    {p₀ : ℝ × ℝ} (hp₀Box : |p₀.1| ≤ cap₁ ∧ |p₀.2| ≤ cap₂) (hp₀Ne : p₀ ≠ (0, 0)) (R_lin : ℝ)
    (P : GuardedCommons2Spec) (hReopen : P.g ≤ P.δ * (1 - P.γ)) :
    (¬ DivisionAcrossConditions.ReachableProvision narrowOverlapAccess [false, true] [false, true] need cap ∧
      ¬ Nonempty (DivisionAcrossConditions.Division narrowOverlapAccess [false, true] [false, true] need cap) ∧
      (∃ t : Nat,
        t ≤ (R₀ - floor) / ((dBase + dPred) - (Y + cPred)) + 1 ∧
        sharedOrbitUncond ⟨floor, R₀, Y, dBase, dPred, cPred⟩ t < floor) ∧
      mOut.wideContinuation < mOut.narrowContinuation) ∧
    ((∀ f ∈ spectralSet (finNatResourceOrder 2),
        f ![cap false, 0] < f ![cap false + 1, c₁Nat + 1]) ∧
      AsymptoticLe (finNatResourceOrder 2) ![cap false, 0] ![cap false + 1, c₁Nat + 1] ∧
      0 ≤ S.sharedDraw A + S.sharedDraw B - S.sharedDraw (A ∪ B) ∧
      Becoming.Viability.Kernel
        ((spectralReductionToWillems R Φ D hStorPos hDrawPos hSupPos).toProcess Allowed)
        guard x₀R) ∧
    (Nonempty (DivisionAcrossConditions.Division widenedOverlapAccess [false, true] [false, true] need cap) ∧
      Becoming.Viability.Kernel (zhigeCoupledProcess cap₁ τ₁ k₁ cap₂ τ₂ k₂)
        (fun p => |p.1| ≤ cap₁ ∧ |p.2| ≤ cap₂) p₀ ∧
      ¬ Becoming.Viability.Kernel
          (crossFeedbackProcess (gainComp (effectiveGain k₁ 0)) (gainComp (effectiveGain k₂ 0)))
          (fun x => smallGainStorage (gainComp (effectiveGain k₁ 0)) (gainComp (effectiveGain k₂ 0))
            (effectiveGain k₁ 0) (effectiveGain k₂ 0) x ≤ R_lin) p₀ ∧
      gc2CoopVec P ∈ SelfGenSet (gc2Game P) 1 ∧
      zhigeHoldVec P ∈ SelfGenSet (gc2Game P) 1 ∧
      (gc2CoopVec P).1 0 + (gc2CoopVec P).1 1 = 2 ∧
      (∀ v ∈ ({gc2CoopVec P, zhigeHoldVec P} : Set (BoxVec 2 (gc2Game P).bound)),
        ∀ i : Fin 2, P.δ ≤ v.1 i)) := by
  have hDiv := widening_boundary_resolves_rival_overlap need cap hNarrowRival hA_fits hTotal_fits
  have hDrain := unguarded_field_predator_drain_wall floor R₀ Y dBase dPred cPred
    hFloorPos hPredOver mOut hOutlay hNoRet
  have hSpecStrict : ∀ f ∈ spectralSet (finNatResourceOrder 2),
      f ![cap false, 0] < f ![cap false + 1, c₁Nat + 1] := by
    intro f hf
    let hPhi := SpectralPoint.ofMem hf
    have hLe : (finNatResourceOrder 2).le
        ((finNatResourceOrder 2).add ![cap false, 0] (finNatResourceOrder 2).one)
        ![cap false + 1, c₁Nat + 1] := by
      intro i
      fin_cases i
      · change cap false + 1 ≤ cap false + 1; exact le_rfl
      · change 0 + 1 ≤ c₁Nat + 1; omega
    have hEval := hPhi.mono hLe
    rw [hPhi.map_add, hPhi.map_one] at hEval
    exact lt_of_lt_of_le (by linarith : f ![cap false, 0] < f ![cap false, 0] + 1) hEval
  have hAsym := (strassen_fritz_strict_comparison (finNatResourceOrder 2)
    ![cap false, 0] ![cap false + 1, c₁Nat + 1] hSpecStrict).2
  have hGlue : 0 ≤ S.sharedDraw A + S.sharedDraw B - S.sharedDraw (A ∪ B) :=
    sub_nonneg.mpr (S.gluing hOverlap)
  have hSpecKern := spectralReduction_sublevel_certifies_kernel
    R Φ D hStorPos hDrawPos hSupPos hNeutralC1 Bound hGuard hx₀R
  have hSat := saturated_zhige_pushback_deters_predator_and_bounds_mutual_loop
    (τ₁ := τ₁) (τ₂ := τ₂) hcap₁ hcap₂ hk₁ hk₂ hEsc hp₀Box hp₀Ne R_lin
  have hForg := forgiving_zhige_reopening_in_selfGenSet P hReopen
  have hSum2 : (gc2CoopVec P).1 0 + (gc2CoopVec P).1 1 = 2 := by
    change (1 : ℝ) + 1 = 2
    norm_num
  exact ⟨⟨hDiv.1, hDiv.2.1, hDrain.1, hDrain.2⟩,
    ⟨hSpecStrict, hAsym, hGlue, hSpecKern⟩,
    ⟨hDiv.2.2.2, hSat.1, hSat.2.2.2, hForg.2.1, hForg.2.2.1, hSum2, hForg.2.2.2.2.2.1⟩⟩

/-- **2b. `c₁` Widening Strictly Lowers the 止戈 Reopening Patience Threshold:**
Expanding along a non-rival coordinate `c₁` (contributing positive dividend `c₁Bonus > 0` coupled
at `α > 0`, yielding `g_wide := c1WidenedTemptation W.g c₁Bonus α`):
1. Strictly reduces the 1-step forgiving reopening patience threshold:
   `zhigeReopenDeltaCrit g_wide W.γ < zhigeReopenDeltaCrit W.g W.γ` (and `gc2DeltaCrit g_wide W.γ < gc2DeltaCrit W.g W.γ`).
2. Shrinks the non-reopening / grim-trigger-only patience region: every `δ < zhigeReopenDeltaCrit g_wide W.γ`
   already satisfies `δ < zhigeReopenDeltaCrit W.g W.γ`, and whenever `g_wide < 1 - W.γ`, there exists
   an interior patience factor `δ_mid ∈ (0, 1)` where pre-`c₁` reopening fails (`δ_mid < zhigeReopenDeltaCrit W.g W.γ`)
   yet post-`c₁` reopening succeeds (`zhigeReopenDeltaCrit g_wide W.γ ≤ δ_mid`).
3. On any `W : WholeSituationSpec` where narrow framing fails cooperation (`W.δ * (1 - W.γ) < (1 - W.δ) * W.g`)
   while `c₁` widening satisfies `g_wide ≤ W.δ * (1 - W.γ)`, `gc2CoopVec` leaves the impossible
   narrow regime (`∉ SelfGenSet (gc2Game specNarrow) 1`) and BOTH `gc2CoopVec specWide` and
   `zhigeHoldVec specWide` enter `SelfGenSet (gc2Game specWide) 1` with genuine PPEs! -/
theorem c1_widening_lowers_zhige_reopen_threshold
    (W : WholeSituationSpec) (c₁Bonus α : ℝ)
    (hc₁ : 0 < c₁Bonus) (hα : 0 < α)
    (hEffPos : 0 < c1WidenedTemptation W.g c₁Bonus α)
    (hNarrowFail : W.δ * (1 - W.γ) < (1 - W.δ) * W.g)
    (hWideReopen : c1WidenedTemptation W.g c₁Bonus α ≤ W.δ * (1 - W.γ)) :
    let g_wide := c1WidenedTemptation W.g c₁Bonus α
    let specNarrow : GuardedCommons2Spec :=
      { δ := W.δ, hδ0 := W.hδ0, hδ1 := W.hδ1, γ := W.γ, hγ0 := W.hγ0, hγ1 := W.hγ1,
        g := W.g, hg := W.hg, l := W.l, hgl := W.hgl }
    let specWide : GuardedCommons2Spec :=
      { δ := W.δ, hδ0 := W.hδ0, hδ1 := W.hδ1, γ := W.γ, hγ0 := W.hγ0, hγ1 := W.hγ1,
        g := g_wide, hg := hEffPos, l := W.l,
        hgl := by
          change c1WidenedTemptation W.g c₁Bonus α ≤ W.l
          unfold c1WidenedTemptation effectiveTemptation
          have hmul : 0 ≤ α * c₁Bonus := mul_nonneg (le_of_lt hα) (le_of_lt hc₁)
          linarith [W.hgl, hmul] }
    zhigeReopenDeltaCrit g_wide W.γ < zhigeReopenDeltaCrit W.g W.γ ∧
    gc2DeltaCrit g_wide W.γ < gc2DeltaCrit W.g W.γ ∧
    (∀ δ : ℝ, δ < zhigeReopenDeltaCrit g_wide W.γ → δ < zhigeReopenDeltaCrit W.g W.γ) ∧
    (g_wide < 1 - W.γ → ∃ δ_mid : ℝ,
      0 < δ_mid ∧ δ_mid < 1 ∧
      zhigeReopenDeltaCrit g_wide W.γ ≤ δ_mid ∧
      δ_mid < zhigeReopenDeltaCrit W.g W.γ) ∧
    (∀ v ∈ SelfGenSet (gc2Game specNarrow) 1, v.1 0 + v.1 1 < 2) ∧
    gc2CoopVec specNarrow ∉ SelfGenSet (gc2Game specNarrow) 1 ∧
    gc2CoopVec specWide ∈ SelfGenSet (gc2Game specWide) 1 ∧
    zhigeHoldVec specWide ∈ SelfGenSet (gc2Game specWide) 1 ∧
    (∃ σC VC, VC [] = gc2CoopVec specWide ∧ IsPublicPerfectEq (gc2Game specWide) σC VC) ∧
    (∃ σH VH, VH [] = zhigeHoldVec specWide ∧ IsPublicPerfectEq (gc2Game specWide) σH VH) ∧
    (∀ v ∈ ({gc2CoopVec specWide, zhigeHoldVec specWide} : Set (BoxVec 2 (gc2Game specWide).bound)),
      ∀ i : Fin 2, W.δ ≤ v.1 i) := by
  intro g_wide specNarrow specWide
  have h1γ : 0 < 1 - W.γ := sub_pos.mpr W.hγ1
  have hgWideLt : g_wide < W.g := by
    unfold g_wide c1WidenedTemptation effectiveTemptation
    have hmul : 0 < α * c₁Bonus := mul_pos hα hc₁
    linarith
  have hReopenLt : zhigeReopenDeltaCrit g_wide W.γ < zhigeReopenDeltaCrit W.g W.γ := by
    unfold zhigeReopenDeltaCrit
    exact div_lt_div_of_pos_right hgWideLt h1γ
  have hCritLt : gc2DeltaCrit g_wide W.γ < gc2DeltaCrit W.g W.γ :=
    wider_passthrough_lowers_deltaCrit hc₁ hα W.hγ1 hEffPos
  have hMid : g_wide < 1 - W.γ → ∃ δ_mid : ℝ,
      0 < δ_mid ∧ δ_mid < 1 ∧
      zhigeReopenDeltaCrit g_wide W.γ ≤ δ_mid ∧
      δ_mid < zhigeReopenDeltaCrit W.g W.γ := by
    intro hLt1γ
    have hCritPos : 0 < zhigeReopenDeltaCrit g_wide W.γ := by
      unfold zhigeReopenDeltaCrit
      exact div_pos hEffPos h1γ
    have hCritLt1 : zhigeReopenDeltaCrit g_wide W.γ < 1 := by
      unfold zhigeReopenDeltaCrit
      exact (div_lt_one h1γ).mpr hLt1γ
    let b := min 1 (zhigeReopenDeltaCrit W.g W.γ)
    have hCritLtB : zhigeReopenDeltaCrit g_wide W.γ < b := lt_min hCritLt1 hReopenLt
    refine ⟨(zhigeReopenDeltaCrit g_wide W.γ + b) / 2, ?_, ?_, ?_, ?_⟩
    · linarith
    · have hb1 : b ≤ 1 := min_le_left _ _
      linarith
    · linarith
    · have hb2 : b ≤ zhigeReopenDeltaCrit W.g W.γ := min_le_right _ _
      linarith
  have hNarrow := coop_impossible_below_threshold specNarrow hNarrowFail
  have hForg := forgiving_zhige_reopening_in_selfGenSet specWide hWideReopen
  exact ⟨hReopenLt, hCritLt, fun δ hδ => lt_trans hδ hReopenLt, hMid,
    hNarrow.1, hNarrow.2, hForg.2.1, hForg.2.2.1, hForg.2.2.2.1, hForg.2.2.2.2.1,
    hForg.2.2.2.2.2.1⟩

/-! ## Part 3: Radical-Asymmetry Horizon & Firewall 2 Limit -/

/-- Critical power-ratio horizon `Λ_crit(θ_dep) := (cap + θ_dep * s_dep) / g₀`, where `cap` is
the weaker boundary's saturated pushback ceiling, `s_dep` is upstream substrate interdependence
scale, `θ_dep ∈ [0, 1]` is interdependence degree, and `g₀ > 0` is baseline unit predation gain. -/
noncomputable def asymmetryHorizon (cap s_dep g₀ θ_dep : ℝ) : ℝ :=
  (cap + θ_dep * s_dep) / g₀

/-- Net predatory gain facing bounded deadband pushback `zhigePush cap τ k x` and upstream
substrate interdependence loss `θ_dep * s_dep` at power ratio `Λ`. -/
noncomputable def netPredationGain (cap τ k g₀ s_dep Λ θ_dep x : ℝ) : ℝ :=
  Λ * g₀ - (|zhigePush cap τ k x| + θ_dep * s_dep)

/-- **3a. Interdependence Restores Deterrence Below the Asymmetry Horizon
(`StoppingConflictDynamics` + `zhigePush` join):**
1. `asymmetryHorizon cap s_dep g₀` is strictly increasing in `θ_dep` (`0 < s_dep`, `0 < g₀`).
2. Even when pure mechanical pushback alone is overwhelmed (`cap < Λ * g₀`, i.e.
   `asymmetryHorizon cap s_dep g₀ 0 < Λ`), whenever `Λ ≤ asymmetryHorizon cap s_dep g₀ θ_dep`,
   any intrusion `τ < |x|` reaching saturated pushback `cap ≤ k * |x|` yields
   `|zhigePush cap τ k x| = cap` and `netPredationGain cap τ k g₀ s_dep Λ θ_dep x ≤ 0`,
   restoring deterrence (and more generally for any `deter ≤ cap`, `deter ≤ k * |x|` with
   `Λ * g₀ ≤ deter + θ_dep * s_dep`).
3. Mutual `zhigeCoupledProcess` remains eternally inside `Viability.Kernel` even in the
   unstable linear regime `1 < k₁ * k₂`, and when post-deterrence temptation satisfies
   `P.g ≤ P.δ * (1 - P.γ)`, cooperative coexistence and reopening hold in `SelfGenSet`. -/
theorem interdependence_restores_deterrence_below_asymmetry_horizon
    {cap τ k g₀ s_dep Λ θ_dep : ℝ}
    (hcap : 0 ≤ cap) (hk : 0 < k) (hg₀ : 0 < g₀) (hs : 0 < s_dep)
    (_hΛ1 : 1 ≤ Λ) (_hθ0 : 0 ≤ θ_dep) (_hθ1 : θ_dep ≤ 1)
    (hExceedsMech : cap < Λ * g₀)
    (hBelowHorizon : Λ ≤ asymmetryHorizon cap s_dep g₀ θ_dep)
    {k₂ cap₂ τ₂ : ℝ} (hcap₂ : 0 ≤ cap₂) (hk₂ : 0 < k₂) (hEsc : 1 < k * k₂)
    {p₀ : ℝ × ℝ} (hp₀Box : |p₀.1| ≤ cap ∧ |p₀.2| ≤ cap₂) (hp₀Ne : p₀ ≠ (0, 0)) (R : ℝ)
    (P : GuardedCommons2Spec) (hReopen : P.g ≤ P.δ * (1 - P.γ)) :
    (∀ θ₁ θ₂ : ℝ, θ₁ < θ₂ → asymmetryHorizon cap s_dep g₀ θ₁ < asymmetryHorizon cap s_dep g₀ θ₂) ∧
    (asymmetryHorizon cap s_dep g₀ 0 < Λ) ∧
    (∀ x : ℝ, τ < |x| → cap ≤ k * |x| →
      |zhigePush cap τ k x| = cap ∧ netPredationGain cap τ k g₀ s_dep Λ θ_dep x ≤ 0) ∧
    (∀ x deter : ℝ, τ < |x| → deter ≤ k * |x| → deter ≤ cap →
      Λ * g₀ ≤ deter + θ_dep * s_dep →
      netPredationGain cap τ k g₀ s_dep Λ θ_dep x ≤ 0) ∧
    Becoming.Viability.Kernel (zhigeCoupledProcess cap τ k cap₂ τ₂ k₂)
      (fun p => |p.1| ≤ cap ∧ |p.2| ≤ cap₂) p₀ ∧
    (gc2CoopVec P ∈ SelfGenSet (gc2Game P) 1 ∧
      zhigeHoldVec P ∈ SelfGenSet (gc2Game P) 1) := by
  have hMono : ∀ θ₁ θ₂ : ℝ, θ₁ < θ₂ →
      asymmetryHorizon cap s_dep g₀ θ₁ < asymmetryHorizon cap s_dep g₀ θ₂ := by
    intro θ₁ θ₂ hlt
    unfold asymmetryHorizon
    exact div_lt_div_of_pos_right (by linarith [mul_lt_mul_of_pos_right hlt hs]) hg₀
  have hAboveZero : asymmetryHorizon cap s_dep g₀ 0 < Λ := by
    unfold asymmetryHorizon
    rw [zero_mul, add_zero, div_lt_iff₀ hg₀]
    exact hExceedsMech
  have hSatDeter : ∀ x : ℝ, τ < |x| → cap ≤ k * |x| →
      |zhigePush cap τ k x| = cap ∧ netPredationGain cap τ k g₀ s_dep Λ θ_dep x ≤ 0 := by
    intro x hOut hSlope
    have hGe := zhigePush_deters_of_gt hcap hk.le hOut hSlope le_rfl
    have hLe := abs_zhigePush_le (τ := τ) (k := k) hcap x
    have hEq : |zhigePush cap τ k x| = cap := le_antisymm hLe hGe
    have hProd : Λ * g₀ ≤ cap + θ_dep * s_dep := by
      unfold asymmetryHorizon at hBelowHorizon
      exact (le_div_iff₀ hg₀).mp hBelowHorizon
    refine ⟨hEq, ?_⟩
    unfold netPredationGain
    rw [hEq]
    linarith
  have hGenDeter : ∀ x deter : ℝ, τ < |x| → deter ≤ k * |x| → deter ≤ cap →
      Λ * g₀ ≤ deter + θ_dep * s_dep →
      netPredationGain cap τ k g₀ s_dep Λ θ_dep x ≤ 0 := by
    intro x deter hOut hSlope hCap hDom
    have hGe := zhigePush_deters_of_gt hcap hk.le hOut hSlope hCap
    unfold netPredationGain
    linarith
  have hKern := saturated_zhige_pushback_deters_predator_and_bounds_mutual_loop
    (τ₁ := τ) (τ₂ := τ₂) hcap hcap₂ hk hk₂ hEsc hp₀Box hp₀Ne R
  have hForg := forgiving_zhige_reopening_in_selfGenSet P hReopen
  exact ⟨hMono, hAboveZero, hSatDeter, hGenDeter, hKern.1, ⟨hForg.2.1, hForg.2.2.1⟩⟩

/-- **3b. Radical Asymmetry Exhausts Mechanical Deterrence & Hits Firewall 2
(`zhigePush` wall + `PredatorDrain` + `asymmetric_power_coalition_complementarity_and_firewall` + `EvaluativeIndependence`):**
Strictly above the critical power-ratio horizon `asymmetryHorizon cap s_dep g₀ θ_dep < Λ`:
1. *(Mechanical deterrent exhaustion)*: for EVERY intrusion `x : ℝ`, `0 < netPredationGain cap τ k g₀ s_dep Λ θ_dep x`
   because `|zhigePush cap τ k x| ≤ cap` by `abs_zhigePush_le`.
2. *(Vanishing interdependence limit `θ_dep → 0`)*: `asymmetryHorizon cap s_dep g₀ θ → cap / g₀`
   as `θ → 0`, and for every `Λ > cap / g₀` there exists `θ_crit > 0` such that for all
   `θ < θ_crit` (including `θ = 0`), `asymmetryHorizon cap s_dep g₀ θ < Λ` and every bounded
   pushback fails (`0 < netPredationGain`).
3. *(Finite-step `PredatorDrain` collapse)*: unblocked net drain exceeding renewal (`Y + cPred < dBase + dPred`)
   collapses `sharedOrbitUncond` below `floor` in finite steps.
4. *(Firewall 2 — `Becoming.EvaluativeIndependence` & `Clearing`)*: in `Clearing`, `.clearer`
   stays active and supported forever while `.dweller` becomes inactive from step 2 on; `Unrestricted`
   is sufficient for `sig` to count `.dweller`'s loss (`Adds`), the empty scope `fun _ _ _ => False`
   omits `.dweller` (`Retains ∧ ¬ Adds`), and universally NO parameter-independent dynamical law
   (`Independent law`) satisfied at `(d, v)` can compel any `Target : D → V → Prop` that fails at
   an uncoupled counter-parameter `v₀` (leaving bounded standpoints / Stratum-3 orientation open). -/
theorem radical_asymmetry_exhausts_mechanics_hits_firewall2
    {cap τ k g₀ s_dep Λ θ_dep : ℝ}
    (hcap : 0 ≤ cap) (hg₀ : 0 < g₀) (hs : 0 < s_dep)
    (hAboveHorizon : asymmetryHorizon cap s_dep g₀ θ_dep < Λ)
    (floor R₀ Y dBase dPred cPred : Nat)
    (hFloorPos : 0 < floor) (hPredOver : Y + cPred < dBase + dPred)
    (mOut : EvaluativeIndependence.ScopeContinuationModel)
    (hOutlay : 0 < mOut.downstreamSupport) (hNoRet : mOut.feedbackSupport = 0)
    {Pos : Type} [Nonempty Pos] {l : Nat → Clearing.Place → Nat}
    (without : Clearing.flow.WithheldLevels Clearing.clearerPart Clearing.web l)
    {D V : Type} (law : D → V → Prop) (hInd : EvaluativeIndependence.Independent law)
    (Target : D → V → Prop) {d : D} {v v₀ : V}
    (hHolds : law d v) (hCounter : ¬ Target d v₀) :
    (∀ x : ℝ, 0 < netPredationGain cap τ k g₀ s_dep Λ θ_dep x) ∧
    (Filter.Tendsto (fun θ : ℝ => asymmetryHorizon cap s_dep g₀ θ) (nhds 0) (nhds (cap / g₀))) ∧
    (cap / g₀ < Λ → ∃ θ_crit : ℝ, 0 < θ_crit ∧
      ∀ θ : ℝ, 0 ≤ θ → θ < θ_crit →
        asymmetryHorizon cap s_dep g₀ θ < Λ ∧
        ∀ x : ℝ, 0 < netPredationGain cap τ k g₀ s_dep Λ θ x) ∧
    ((∃ t : Nat,
        t ≤ (R₀ - floor) / ((dBase + dPred) - (Y + cPred)) + 1 ∧
        sharedOrbitUncond ⟨floor, R₀, Y, dBase, dPred, cPred⟩ t < floor) ∧
      mOut.wideContinuation < mOut.narrowContinuation) ∧
    ((∀ t, Clearing.web.active t .clearer ∧ Clearing.web.Supported t .clearer) ∧
      (∀ k, ¬ Clearing.web.active (0 + 2 + k) .dweller) ∧
      (∀ sig : Pos → Nat → Clearing.Formation → Prop, Unrestricted sig → ∀ p,
        Clearing.web.Adds sig p l Clearing.web.level ∧ ¬ Clearing.web.Retains sig p Clearing.web.level l) ∧
      (∀ p : Pos, Clearing.web.Retains (fun _ _ _ => False) p Clearing.web.level l ∧
        ¬ Clearing.web.Adds (fun _ _ _ => False) p l Clearing.web.level)) ∧
    (¬ (∀ d' v', law d' v' → Target d' v')) ∧
    (let clearingLaw : Unit → (Pos → Nat → Clearing.Formation → Prop) → Prop :=
      fun _ _ => ∀ t, Clearing.web.active t .clearer ∧ Clearing.web.Supported t .clearer
     let clearingAddsDweller : Unit → (Pos → Nat → Clearing.Formation → Prop) → Prop :=
      fun _ sig => ∀ p : Pos, Clearing.web.Adds sig p l Clearing.web.level
     EvaluativeIndependence.Independent clearingLaw ∧
     ¬ (∀ u sig, clearingLaw u sig → clearingAddsDweller u sig)) := by
  have hExhaust : ∀ x : ℝ, 0 < netPredationGain cap τ k g₀ s_dep Λ θ_dep x := by
    intro x
    unfold netPredationGain
    have hPushLe : |zhigePush cap τ k x| ≤ cap := abs_zhigePush_le (τ := τ) (k := k) hcap x
    have hProd : cap + θ_dep * s_dep < Λ * g₀ := by
      unfold asymmetryHorizon at hAboveHorizon
      exact (div_lt_iff₀ hg₀).mp hAboveHorizon
    linarith
  have hTendsto : Filter.Tendsto (fun θ : ℝ => asymmetryHorizon cap s_dep g₀ θ)
      (nhds 0) (nhds (cap / g₀)) := by
    have hCont : Continuous (fun θ : ℝ => asymmetryHorizon cap s_dep g₀ θ) := by
      unfold asymmetryHorizon
      continuity
    have h0 : asymmetryHorizon cap s_dep g₀ 0 = cap / g₀ := by
      unfold asymmetryHorizon
      ring
    simpa [h0] using (hCont.continuousAt (x := (0 : ℝ))).tendsto
  have hVanish : cap / g₀ < Λ → ∃ θ_crit : ℝ, 0 < θ_crit ∧
      ∀ θ : ℝ, 0 ≤ θ → θ < θ_crit →
        asymmetryHorizon cap s_dep g₀ θ < Λ ∧
        ∀ x : ℝ, 0 < netPredationGain cap τ k g₀ s_dep Λ θ x := by
    intro hBase
    have hCapLt : cap < Λ * g₀ := (div_lt_iff₀ hg₀).mp hBase
    refine ⟨(Λ * g₀ - cap) / s_dep, div_pos (sub_pos.mpr hCapLt) hs, fun θ _hθ0 hθ => ?_⟩
    have hMul : θ * s_dep < Λ * g₀ - cap := (lt_div_iff₀ hs).mp hθ
    have hHor : asymmetryHorizon cap s_dep g₀ θ < Λ := by
      unfold asymmetryHorizon
      exact (div_lt_iff₀ hg₀).mpr (by linarith)
    refine ⟨hHor, fun x => ?_⟩
    unfold netPredationGain
    have hPushLe : |zhigePush cap τ k x| ≤ cap := abs_zhigePush_le (τ := τ) (k := k) hcap x
    linarith
  have hDrain := unguarded_field_predator_drain_wall floor R₀ Y dBase dPred cPred
    hFloorPos hPredOver mOut hOutlay hNoRet
  have hAsym := asymmetric_power_coalition_complementarity_and_firewall
    1 1 2 1 1 1 1 3 2
    (le_refl 1) (le_refl 1) (by omega) (by omega) (by omega) (by omega)
    (Pos := Pos) (l := l) without
  have hFireGen := hInd.cannot_entail_dep hHolds hCounter
  let clearingLaw : Unit → (Pos → Nat → Clearing.Formation → Prop) → Prop :=
    fun _ _ => ∀ t, Clearing.web.active t .clearer ∧ Clearing.web.Supported t .clearer
  let clearingAddsDweller : Unit → (Pos → Nat → Clearing.Formation → Prop) → Prop :=
    fun _ sig => ∀ p : Pos, Clearing.web.Adds sig p l Clearing.web.level
  have hClrInd : EvaluativeIndependence.Independent clearingLaw :=
    EvaluativeIndependence.independent_of_dynamics
      (fun (_ : Unit) => ∀ t, Clearing.web.active t .clearer ∧ Clearing.web.Supported t .clearer)
  have hClrHolds : clearingLaw () (fun _ _ _ => False) := hAsym.2.2.1
  have hClrFails : ¬ clearingAddsDweller () (fun _ _ _ => False) := by
    intro hAll
    obtain ⟨p⟩ := ‹Nonempty Pos›
    exact (hAsym.2.2.2.2.2 p).2 (hAll p)
  exact ⟨hExhaust, hTendsto, hVanish, hDrain, hAsym.2.2, hFireGen, hClrInd,
    hClrInd.cannot_entail_dep (Target := clearingAddsDweller)
      (d := ()) (v := fun _ _ _ => False) (v₀ := fun _ _ _ => False) hClrHolds hClrFails⟩

/-- **3c. Concrete Non-Vacuous Witness (`asymmetric_zhige_concrete_witness`):**
Demonstrates joint satisfiability of the `c₁` reopening phase flip (`δ = 3/5`, `γ = 1/2`, `g = 1`,
`c₁Bonus = 3/4`) and the asymmetry horizon crossing (`cap = 2`, `s_dep = 4`, `g₀ = 1`, `Λ = 4`:
deterred at `θ_dep = 3/4` where `Λ ≤ 5`, exhausted for all `x : ℝ` at `θ_dep = 1/4` where
`3 < Λ`). -/
theorem asymmetric_zhige_concrete_witness :
    let W : WholeSituationSpec :=
      { δ := 3 / 5
        hδ0 := by norm_num
        hδ1 := by norm_num
        γ := 1 / 2
        hγ0 := by norm_num
        hγ1 := by norm_num
        g := 1
        hg := by norm_num
        fightBurden := 1
        hFight := by norm_num
        l := 1
        hgl := by norm_num }
    let g_wide := c1WidenedTemptation W.g (3 / 4) 1
    let specNarrow : GuardedCommons2Spec :=
      { δ := W.δ, hδ0 := W.hδ0, hδ1 := W.hδ1, γ := W.γ, hγ0 := W.hγ0, hγ1 := W.hγ1,
        g := W.g, hg := W.hg, l := W.l, hgl := W.hgl }
    let specWide : GuardedCommons2Spec :=
      { δ := W.δ, hδ0 := W.hδ0, hδ1 := W.hδ1, γ := W.γ, hγ0 := W.hγ0, hγ1 := W.hγ1,
        g := g_wide, hg := by unfold g_wide c1WidenedTemptation effectiveTemptation; norm_num,
        l := W.l, hgl := by unfold g_wide c1WidenedTemptation effectiveTemptation; norm_num }
    (zhigeReopenDeltaCrit g_wide W.γ = 1 / 2 ∧
      zhigeReopenDeltaCrit W.g W.γ = 2 ∧
      gc2CoopVec specNarrow ∉ SelfGenSet (gc2Game specNarrow) 1 ∧
      gc2CoopVec specWide ∈ SelfGenSet (gc2Game specWide) 1 ∧
      zhigeHoldVec specWide ∈ SelfGenSet (gc2Game specWide) 1) ∧
    (asymmetryHorizon 2 4 1 0 = 2 ∧
      asymmetryHorizon 2 4 1 (3 / 4) = 5 ∧
      netPredationGain 2 1 1 1 4 4 (3 / 4) 3 ≤ 0 ∧
      asymmetryHorizon 2 4 1 (1 / 4) = 3 ∧
      ∀ x : ℝ, 0 < netPredationGain 2 1 1 1 4 4 (1 / 4) x) := by
  intro W g_wide specNarrow specWide
  have hEffPos : 0 < c1WidenedTemptation W.g (3 / 4) 1 := by
    unfold c1WidenedTemptation effectiveTemptation; norm_num
  have hNarrowFail : W.δ * (1 - W.γ) < (1 - W.δ) * W.g := by norm_num
  have hWideReopen : c1WidenedTemptation W.g (3 / 4) 1 ≤ W.δ * (1 - W.γ) := by
    unfold c1WidenedTemptation effectiveTemptation; norm_num
  have hFlip := c1_widening_lowers_zhige_reopen_threshold W (3 / 4) 1
    (by norm_num) (by norm_num) hEffPos hNarrowFail hWideReopen
  have hReopenW : zhigeReopenDeltaCrit g_wide W.γ = 1 / 2 := by
    unfold zhigeReopenDeltaCrit g_wide c1WidenedTemptation effectiveTemptation
    norm_num
  have hReopenN : zhigeReopenDeltaCrit W.g W.γ = 2 := by
    unfold zhigeReopenDeltaCrit
    norm_num
  have hH0 : asymmetryHorizon 2 4 1 0 = 2 := by unfold asymmetryHorizon; norm_num
  have hH34 : asymmetryHorizon 2 4 1 (3 / 4) = 5 := by unfold asymmetryHorizon; norm_num
  have hH14 : asymmetryHorizon 2 4 1 (1 / 4) = 3 := by unfold asymmetryHorizon; norm_num
  have hDeter34 : netPredationGain 2 1 1 1 4 4 (3 / 4) 3 ≤ 0 := by
    have hGe : (2 : ℝ) ≤ |zhigePush 2 1 1 3| :=
      zhigePush_deters_of_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    unfold netPredationGain
    linarith
  have hExhaust14 : ∀ x : ℝ, 0 < netPredationGain 2 1 1 1 4 4 (1 / 4) x := by
    intro x
    have hLe : |zhigePush 2 1 1 x| ≤ 2 := abs_zhigePush_le (by norm_num) x
    unfold netPredationGain
    linarith
  exact ⟨⟨hReopenW, hReopenN, hFlip.2.2.2.2.2.1, hFlip.2.2.2.2.2.2.1, hFlip.2.2.2.2.2.2.2.1⟩,
    ⟨hH0, hH34, hDeter34, hH14, hExhaust14⟩⟩

end OpenFrontier.AsymmetricZhige
