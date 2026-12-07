import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import EvaluativeLegitimacy.ReturningPersistenceAndMultiLevel
import EvaluativeLegitimacy.StandardLegitimacyAndRevision
import EvaluativeLegitimacy.RetrospectiveEndorsementWall

/-!
# EvaluativeLegitimacy — Returning-Loop Persistence, Multi-Level Carrying, & J4 Standard Legitimacy

Pure `0`-axiom (`[]`), `Init`-only `L1` package (`0` `propext`, `0` `Classical.choice`, `0`
`Quot.sound`, `0` `sorry`, `0` warnings; zero `Mathlib`, zero `UniversalKernel`, zero
`QuantumOperatorLayer`), closing the remaining formal clauses of `08-METHOD.md` Item 3 and `J4`
Pillars 1–3 (`07-SIGNIFICANCE.md` §1 `#with-respect-to` & `ETHICAL-LEARNING.md` §5):

1. **`EvaluativeLegitimacy.ReturningPersistenceAndMultiLevel` (`08-METHOD.md` Item 3a–b):**
   - Exact `iff` / coinductive `Gfp` persistence characterization for `ReachReturns`-style loops
     along unbounded runs (`reachReturns_iff_modal_closed`, `returning_persistence_iff_gfp`,
     `returning_loop_persists_along_run`, `returning_persists_of_support_closed`) paired with the
     inhabited unclosed-support decay counterexample (`DecayLoop`).
   - Multi-step & multi-condition extension of `carried_iff_rising`
     (`carried_multi_step_cond_iff_rising_supermodular`, `carried_two_conds_at_step_iff`,
     `MultiListLayers.carry_conjunctive_sum`), paired with the disjunctive supermodularity wall
     (`disjunctive_response_not_carried`) and multi-condition confounding wall
     (`multi_condition_confounding_wall`).
2. **`EvaluativeLegitimacy.StandardLegitimacyAndRevision` (`J4` Pillars 1–2):**
   - Standard-to-target coupling soundness vs. proxy alienation
     (`standard_sound_iff_target_fiber_closed`, `proxy_alienation_refutes_standard`,
     `standard_refinement_separates`, `ProxyAlienationWitness`).
   - Affected-party readability & revisability channel via `Becoming.ClosedCapture`
     (`affected_readable_iff_decoder`, `silenced_revision_closed_capture_lock`,
     `open_revision_turns_captured_rule`, `revision_vs_silenced_capture_witness`,
     `credible_revision_exit_triggers_finite_steps`, `blocked_revision_exit_unchecked_forever`).
3. **`EvaluativeLegitimacy.RetrospectiveEndorsementWall` (`J4` Pillar 3):**
   - Explicit 3-regime separation of `GenuineCoLearning`, `CoerciveEndorsedShaping`, and
     `VoluntaryQuietExit` (`three_regime_pairwise_disjoint`,
     `later_endorsement_cannot_authorize_coercive_formation`, `activity_narrowing_not_degeneration`).
   - Inter-standard legitimacy without a sovereign external judge (`no_sovereign_external_judge`),
     plus explicit `验 ⊭` (`legitimacy_finite_prefix_cannot_certify`) and `独 ⊭`
     (`legitimacy_mechanics_cannot_entail_normative`) boundaries.

## Scope & Limitations (Rule 2 Admission Card)
- **Proved inside this package:** Constructive `Init`-only theorems over `ReturningRunState`,
  `MultiCoordLayers`, `MultiListLayers`, `EvaluativeStandard`, `ClosedCapture`, `RevisionPressureCfg`,
  `FormationHistory`, `StandardRelationProfile`, and `LegitimacyMechanics`.
- **Explicit package disjointness:** `EvaluativeLegitimacy` (`Row JL1`) is disjoint from `OCB1`
  (`OpenCarrierIdentity`), `MG1` (`MindGenesisChain`), `FM2` (`InstitutionalDynamics`), `KD1`
  (`Becoming.Kernel.*`), and all heavy Mathlib periphery packages.
- **Not proved & failure walls (Rule 2):**
  1. *Empirical correspondence wall:* Checking these Lean theorems never establishes that any real
     institution, alignment metric, or learning history satisfies `TargetFiberClosed`,
     `FormativelyLegitimate`, or `InterStandardLegitimate`.
  2. *Model–World boundary (`验 ⊭`):* Finite quiet logs or finite prefixes never certify eternal
     non-silencing or absence of capture (`legitimacy_finite_prefix_cannot_certify`).
  3. *Evaluative boundary (`独 ⊭`):* Coupling, revision, and non-coercive formation mechanics never
     entail a normative orientation (`legitimacy_mechanics_cannot_entail_normative`).
  4. *Discrete arithmetic idealization:* Level carrying, reserve triggers, and capture loops are
     modeled over discrete `Nat` steps and boolean indicators.
-/

namespace EvaluativeLegitimacy

open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open EvaluativeLegitimacy.ReturningPersistenceAndMultiLevel
open EvaluativeLegitimacy.StandardLegitimacyAndRevision
open EvaluativeLegitimacy.RetrospectiveEndorsementWall

set_option genInjectivity false in
/-- Master synthesis witness uniting Item 3(a) returning-loop persistence & decay, Item 3(b)
multi-step/multi-condition level carrying & walls, `J4` Pillars 1–3, and the `验 ⊭` / `独 ⊭`
non-entailment boundaries under `0` axioms. -/
structure EvaluativeLegitimacyMasterWitness : Prop where
  decayLoopBreaksGfp :
    ReturningInvariant (DecayLoop.decayState 0) ∧
    ¬ Gfp (guardBoxOp DecayLoop.decayStep ReturningInvariant) (DecayLoop.decayState 0)
  multiCoordCarryingAndWall :
    (MultiCoordLayers.RisingSupermodular (fun x y => x * y) 2 2 ∧
      ∀ (d₁ d₂ c : Bool), d₂ ≠ d₁ →
        ∃ (law : ExchangeLaw (Nat × Nat) Bool) (W : Web (Nat × Nat) Bool) (us : List (Nat × Nat)),
          law.Through W thresholdOnly (fun _ => false) ∧
          (∀ u, u ∈ us → NeedsSupportUpTo law W 1 u) ∧
          law.CarriesGiving us 1 c (fun l => l 1 d₁ ≤ 2 ∧ l 1 d₂ ≤ 2)
            (fun l => l 1 d₁ * l 1 d₂)) ∧
    (∀ (d₁ d₂ c : Bool), d₂ ≠ d₁ →
      ¬ ∃ (law : ExchangeLaw (Nat × Nat) Bool) (W : Web (Nat × Nat) Bool) (us : List (Nat × Nat)),
        law.Through W thresholdOnly (fun _ => false) ∧
        (∀ u, u ∈ us → NeedsSupportUpTo law W 1 u) ∧
        law.CarriesGiving us 1 c (fun l => l 1 d₁ ≤ 1 ∧ l 1 d₂ ≤ 1)
          (fun l => cond (Nat.ble 1 (l 1 d₁) || Nat.ble 1 (l 1 d₂)) 1 0))
  proxyAlienationAndSilencedCapture :
    (¬ ∃ passes : Nat → Prop,
      ∀ s, passes (ProxyAlienationWitness.proxyMetric s) ↔ ProxyAlienationWitness.TargetHealthy s) ∧
    (∀ t : Nat, t ≤ (Becoming.ClosedCapture.Beyond.closed t).1.2) ∧
    (∀ cfg : RevisionPressureCfg, cfg.inflow < cfg.baseDrain + cfg.exitPressure →
      revTrace cfg.inflow (cfg.baseDrain + cfg.exitPressure) cfg.initReserve (revTriggerSteps cfg) ≤
        cfg.threshold)
  retrospectiveEndorsementAndBoundaries :
    (∀ h, CoerciveEndorsedShaping h → ¬ FormativelyLegitimate h) ∧
    (∀ auth : FormationHistory → Prop,
      Closed (fun h₁ h₂ => endorsementGoodsSummary h₁ = endorsementGoodsSummary h₂) auth →
      ¬ ((∀ h, FormativelyLegitimate h → auth h) ∧ (∀ h, auth h → FormativelyLegitimate h))) ∧
    InterStandardLegitimate legitProfile ∧
    ¬ InterStandardLegitimate capturedProfile ∧
    ¬ (∀ m o, MechanicsLaw m o → TargetOrientation o)

/-- Shared rising-supermodular proof for `fun x y => x * y` on `[0..2] × [0..2]`. -/
theorem mul_rising_supermodular : MultiCoordLayers.RisingSupermodular (fun x y => x * y) 2 2 := by
  refine ⟨fun x₁ x₂ _ _ => Nat.mul_le_mul_right x₂ (Nat.le_succ x₁),
          fun x₁ x₂ _ _ => Nat.mul_le_mul_left x₁ (Nat.le_succ x₂),
          fun x₁ x₂ _ _ => ?_⟩
  show (x₁ + 1) * x₂ + x₁ * (x₂ + 1) ≤ x₁ * x₂ + (x₁ + 1) * (x₂ + 1)
  rw [Nat.succ_mul x₁ x₂, Nat.mul_add x₁ x₂ 1, Nat.mul_one,
      Nat.succ_mul x₁ (x₂ + 1), Nat.mul_add x₁ x₂ 1, Nat.mul_one]
  have hEqL : (x₁ * x₂ + x₂) + (x₁ * x₂ + x₁) = x₁ * x₂ + (x₁ * x₂ + (x₁ + x₂)) := by
    rw [Nat.add_assoc (x₁ * x₂) x₂ (x₁ * x₂ + x₁),
        Nat.add_comm x₂ (x₁ * x₂ + x₁),
        Nat.add_assoc (x₁ * x₂) x₁ x₂]
  have hEqR : x₁ * x₂ + (x₁ * x₂ + x₁ + (x₂ + 1)) = x₁ * x₂ + (x₁ * x₂ + (x₁ + x₂)) + 1 := by
    rw [← Nat.add_assoc (x₁ * x₂ + x₁) x₂ 1,
        Nat.add_assoc (x₁ * x₂) x₁ x₂,
        Nat.add_assoc (x₁ * x₂) (x₁ * x₂ + (x₁ + x₂)) 1]
  rw [hEqL, hEqR]
  exact Nat.le_succ _

/-- **Master Synthesis Theorem (`evaluative_legitimacy_master_synthesis`):**
constructs an explicit `0`-axiom witness jointly realizing all clauses of `08-METHOD.md` Item 3a–b
and `J4` Pillars 1–3 alongside the `验 ⊭` and `独 ⊭` boundaries. -/
theorem evaluative_legitimacy_master_synthesis : EvaluativeLegitimacyMasterWitness where
  decayLoopBreaksGfp := ⟨DecayLoop.decay_init_returns_and_supported, DecayLoop.decay_not_in_gfp⟩
  multiCoordCarryingAndWall :=
    ⟨⟨mul_rising_supermodular,
      fun d₁ d₂ c hNe =>
        (carried_multi_step_cond_iff_rising_supermodular d₁ d₂ c (fun x y => x * y)
          1 1 1 2 2 (Nat.le_refl 1) (Nat.le_refl 1) fun ⟨_, hd⟩ => hNe hd).mpr
          mul_rising_supermodular⟩,
     fun d₁ d₂ c hNe =>
      (disjunctive_response_not_carried d₁ d₂ c 1 1 1 (Nat.le_refl 1) (Nat.le_refl 1)
        fun ⟨_, hd⟩ => hNe hd).2.2⟩
  proxyAlienationAndSilencedCapture :=
    ⟨ProxyAlienationWitness.proxy_alienation_witness_holds.2.2.2,
     fun t => (revision_vs_silenced_capture_witness t).1.1,
     credible_revision_exit_triggers_finite_steps⟩
  retrospectiveEndorsementAndBoundaries :=
    ⟨three_regime_pairwise_disjoint.2.2,
     later_endorsement_cannot_authorize_coercive_formation.2,
     legitProfile_holds,
     capturedProfile_fails,
     legitimacy_mechanics_cannot_entail_normative⟩

/-- Joint finite-prefix (`验 ⊭`) and evaluative-independence (`独 ⊭`) boundary summary over
`EvaluativeLegitimacy`. -/
theorem evaluative_legitimacy_dual_boundaries (T : Nat)
    (cert : (Nat → Bool) → Prop)
    (hClosed : Closed (fun a b => evalTracePrefix T a = evalTracePrefix T b) cert) :
    ¬ ((∀ tr, (∀ n, tr n = true) → cert tr) ∧ (∀ tr, cert tr → (∀ n, tr n = true))) ∧
    ¬ (∀ m o, MechanicsLaw m o → TargetOrientation o) :=
  ⟨legitimacy_finite_prefix_cannot_certify T cert hClosed,
   legitimacy_mechanics_cannot_entail_normative⟩

end EvaluativeLegitimacy
