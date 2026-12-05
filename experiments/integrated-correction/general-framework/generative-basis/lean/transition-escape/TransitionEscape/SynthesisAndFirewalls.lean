import TransitionEscape.Core
import TransitionEscape.CoalitionBasinDynamics
import Becoming.Kernel.Modal
import Becoming.EvaluativeIndependence
import Becoming.PremiseRecognition

/-!
# Meta-Attractor Transition Dynamics — Master Synthesis & Dual Firewalls (`TransitionEscape.SynthesisAndFirewalls`)

`FPC6` Deep-Water 2 (`L2` layer): Mathlib standard 3 axioms (`propext`, `Classical.choice`,
`Quot.sound`), ZERO project-L3 imports, `0` `sorry`, `0` `private`/`lemma`/`class`/unnamed
`instance`, `0` banned market words in declaration names.

Joins `TransitionEscape.Core` (`L1`, strictly `0` axioms) and
`TransitionEscape.CoalitionBasinDynamics` (`L2`) into:

1. **Firewall 2 Compliance (`transition_bridge_firewall2_not_entails`,
   `firewall2_viable_transition_declinable_witness`):**
   - Directly invokes BOTH `Becoming.Kernel.Modal.Closed.not_entails` (`ParamIndep`) AND
     `Becoming.EvaluativeIndependence.independent_of_dynamics` (`cannot_entail_dep`) plus
     `ConstructiveSynthesis.APS.coexistence_preserves_not_entails`:
   - Proves that even when a full transition bridge (`ViableTransitionBridgeFull`) holds
     (L1 super-threshold viability, staged ladder `OpenFuture`, external-port non-recapture,
     L2 seedbed invasion & hysteresis, `m`-stage threshold flip `< 1/2`, `止戈` bounded deterrence
     & forgiving PPE, and KMR cooperative stochastic stability `δ_N`), bare dynamics NEVER entails
     that agents *must* take the transition (`¬ ∀ d v, ViableTransitionBridgeFull d → MustTake d v`)
     nor entails `Becoming.Unrestricted`.
2. **Firewall 1 Compliance (`transition_firewall1_empirical_humility`):**
   - Joins `TransitionEscape.transition_firewall1_concrete_witness` (`Becoming.FinitePrefixFirewall`)
     to prove that finite passing transition-window logs never certify eternal non-recapture or
     eternal premise satisfaction.
3. **Master Closure Theorem (`fpc6_transition_escape_master_closure`):**
   - Unifies by proof term:
     (1) Unilateral / sub-threshold "eaten while leaving" & one-shot headroom impossibility walls;
     (2) Constructive safe transition bridge (seedbed assortment + hysteresis + `止戈` + staged
         conditional commitment step-ladder + binding anti-equivocation wall);
     (3) Anti-recapture / non-totalization guard (`ClosedCapture` broken by external loss ports);
     (4) Finite-population KMR stochastic basin-crossing flip (`δ_0 → δ_10`);
     (5) Firewall 1 & Firewall 2 compliance.

Rule 2 boundary: no empirical transfer of `(g, l, δ, q, r, ρ, a, ε)` or normative obligation is
derived from these theorems.
-/

namespace TransitionEscape.SynthesisAndFirewalls

open TransitionEscape
open TransitionEscape.CoalitionBasinDynamics
open Becoming
open Becoming.EvaluativeIndependence
open ConstructiveSynthesis.APS
open ConstructiveSynthesis.ReflectiveCapture
open OverlappingBoundaries
open OpenConcern.ReplicatorThresholds
open OpenFrontier.BasinSelectionFirewall
open FrontierB.MarkovBasinStability
open OperationalSpace (detProcess)
open Set Filter

/-! ## Section 1: Full Dynamical Transition-Bridge Configuration & Firewall 2 (`ParamIndep`) -/

/-- Bundled full L1+L2 dynamical transition-bridge configuration (contains zero evaluative fields). -/
structure FullTransitionBridgeSpec where
  l1 : TransitionBridgeL1Spec
  core : StagePayoffCore
  lockedKnobs : InterfaceKnobs
  openKnobs : InterfaceKnobs
  seedAssort : ℝ
  stages : ℕ
  popN : ℕ

/-- Purely dynamical viability predicate on `FullTransitionBridgeSpec`:
    1. L1 bridge viability (super-threshold exit, staged ladder viability + reach + `OpenFuture`);
    2. Cooperative surplus positive on both `lockedKnobs` and `openKnobs`, with `zhige` reopening;
    3. Seedbed assortment exceeds `seedbedAssortCrit` (`< 1`);
    4. `stages`-step conditional commitment flips `stagedTipping < 1/2`;
    5. Under `openKnobs` at population `popN ≥ 2`, KMR resistance strictly favours cooperation
       (`kmrResistToCoop < kmrResistToDefect`) so `kmrStationary` converges to `δ_N`. -/
def ViableTransitionBridgeFull (d : FullTransitionBridgeSpec) : Prop :=
  ViableTransitionBridgeL1 d.l1 ∧
  0 < coopSurplus d.core d.lockedKnobs ∧
  0 < coopSurplus d.core d.openKnobs ∧
  d.core.g ≤ d.core.δ * d.openKnobs.q ∧
  seedbedAssortCrit d.core d.lockedKnobs < d.seedAssort ∧
  d.seedAssort < 1 ∧
  2 ≤ d.stages ∧
  stagedTipping d.core d.lockedKnobs d.stages < 1 / 2 ∧
  2 ≤ d.popN ∧
  kmrResistToCoop d.popN d.core d.openKnobs < kmrResistToDefect d.popN d.core d.openKnobs ∧
  Tendsto (fun ε => kmrStationary d.popN d.core d.openKnobs ε (Fin.last d.popN))
    (nhdsWithin 0 (Ioi 0)) (nhds 1)

/-- Concrete non-vacuous witness inhabiting `ViableTransitionBridgeFull`. -/
noncomputable def concreteFullTransitionBridge : FullTransitionBridgeSpec where
  l1 := concreteViableBridgeL1
  core := fixedStageCore
  lockedKnobs := subcriticalKnobs
  openKnobs := supercriticalKnobs
  seedAssort := 4 / 5
  stages := 4
  popN := 10

theorem concreteFullTransitionBridge_holds :
    ViableTransitionBridgeFull concreteFullTransitionBridge := by
  have hL1 := concreteViableBridgeL1_holds
  have hSurpLock : 0 < coopSurplus fixedStageCore subcriticalKnobs := by
    unfold coopSurplus uCC uDC fixedStageCore subcriticalKnobs
    norm_num
  have hSurpOpen : 0 < coopSurplus fixedStageCore supercriticalKnobs := by
    unfold coopSurplus uCC uDC fixedStageCore supercriticalKnobs
    norm_num
  have hZhige : fixedStageCore.g ≤ fixedStageCore.δ * supercriticalKnobs.q := by
    unfold fixedStageCore supercriticalKnobs
    norm_num
  have hSep := concrete_transition_separation_witness
  have hFlip := interface_knobs_flip_markov_stationary_limit
  have hResistLt : kmrResistToCoop 10 fixedStageCore supercriticalKnobs <
      kmrResistToDefect 10 fixedStageCore supercriticalKnobs := by
    rw [hFlip.2.2.2.1, hFlip.2.2.2.2.1]
    decide
  exact ⟨hL1, hSurpLock, hSurpOpen, hZhige, hSep.2.2.2.1.1,
    by norm_num [concreteFullTransitionBridge], by decide,
    hSep.2.2.2.2.1, by decide, hResistLt, hFlip.2.2.2.2.2.2.2.1⟩

/-- **Firewall 2 (Full L1+L2 `ParamIndep` / `not_entails`):**
Even when a transition bridge is **fully viable** (`ViableTransitionBridgeFull d`), the dynamical
law `fun d _ => ViableTransitionBridgeFull d` satisfies `Becoming.Kernel.Modal.ParamIndep`
(`EvaluativeIndependence.Independent`) with respect to EVERY external normative/choice type `V`.
Consequently:
1. By `Becoming.Kernel.Modal.Closed.not_entails` / `Independent.cannot_entail_dep`, a viable
   transition bridge NEVER entails any normative requirement `MustTake d v` that some choice `v₀`
   declines at a viable bridge `d`;
2. It NEVER entails `Becoming.Unrestricted sig`;
3. Concrete non-vacuous witness: at `concreteFullTransitionBridge`, both taking (`true`) and
   declining (`false`) the transition remain consistent with the full dynamical bridge, and on
   `fixedStageCore` + `supercriticalKnobs`, APS coexistence still blocks deriving equilibrium
   selection (`coexistence_preserves_not_entails`). -/
theorem transition_bridge_firewall2_not_entails {V : Type*}
    (MustTake : FullTransitionBridgeSpec → V → Prop)
    {d : FullTransitionBridgeSpec} (hViable : ViableTransitionBridgeFull d)
    {v₀ : V} (hDecline : ¬ MustTake d v₀) :
    let law : FullTransitionBridgeSpec → V → Prop := fun d' _ => ViableTransitionBridgeFull d'
    Becoming.Kernel.Modal.ParamIndep law ∧
    EvaluativeIndependence.Independent law ∧
    ¬ (∀ d' v, law d' v → MustTake d' v) ∧
    (¬ ∀ choice : Bool, ViableTransitionBridgeFull concreteFullTransitionBridge → choice = true) ∧
    (¬ ∀ sig : Unit → Nat → Unit → Prop,
        ViableTransitionBridgeFull concreteFullTransitionBridge → Becoming.Unrestricted sig) := by
  intro law
  have hParam : Becoming.Kernel.Modal.ParamIndep law := fun _ _ _ h => h
  have hInd : EvaluativeIndependence.Independent law :=
    EvaluativeIndependence.independent_of_dynamics ViableTransitionBridgeFull
  have hNotMust : ¬ (∀ d' v, law d' v → MustTake d' v) :=
    hParam.cannot_entail_dep (d := d) (v := v₀) hViable hDecline
  have hNotBool :
      ¬ (∀ choice : Bool, ViableTransitionBridgeFull concreteFullTransitionBridge → choice = true) :=
    fun hAll => Bool.noConfusion (hAll false concreteFullTransitionBridge_holds)
  have hNotUnr : ¬ ∀ sig : Unit → Nat → Unit → Prop,
      ViableTransitionBridgeFull concreteFullTransitionBridge → Becoming.Unrestricted sig :=
    fun hAll => hAll (fun _ _ _ => False) concreteFullTransitionBridge_holds ((), 0, ())
  exact ⟨hParam, hInd, hNotMust, hNotBool, hNotUnr⟩

/-- **Concrete Firewall 2 Declinability & APS Coexistence Witness:**
At `concreteFullTransitionBridge`, the bridge is genuinely viable, yet bare dynamics entails
neither `choice = true` (taking the transition) nor selecting `(1, 1)` over `(0, 0)` in `APS`. -/
theorem firewall2_viable_transition_declinable_witness :
    ViableTransitionBridgeFull concreteFullTransitionBridge ∧
    (¬ ∀ d (choice : Bool), ViableTransitionBridgeFull d → choice = true) ∧
    (let apsLaw : GuardedCommons2Spec → (Fin 2 → ℝ) → Prop :=
       fun Q _ => gc2CoopVec Q ∈ SelfGenSet (gc2Game Q) 1 ∧
                  gc2DefectVec Q ∈ SelfGenSet (gc2Game Q) 1
     EvaluativeIndependence.Independent apsLaw ∧
     ¬ (∀ Q v, apsLaw Q v →
         (∃ hv, (⟨v, hv⟩ : BoxVec 2 (gc2Game Q).bound) ∈ SelfGenSet (gc2Game Q) 1) →
         v = fun _ => 1)) := by
  have hF2 := transition_bridge_firewall2_not_entails
    (MustTake := fun _ (choice : Bool) => choice = true)
    concreteFullTransitionBridge_holds (v₀ := false) (by decide)
  let P := toGC2Spec fixedStageCore supercriticalKnobs.q supercriticalKnobs.hqHalf
    supercriticalKnobs.hq1
  have hTh : (1 - P.δ) * P.g ≤ P.δ * (1 - P.γ) := by
    dsimp only [P, toGC2Spec, fixedStageCore, supercriticalKnobs]
    norm_num
  have hAPS := coexistence_preserves_not_entails P hTh
  exact ⟨concreteFullTransitionBridge_holds, hF2.2.2.1, ⟨hAPS.2.2.2.1, hAPS.2.2.2.2.1⟩⟩

/-! ## Section 2: Firewall 1 Compliance & Master `FPC6` Closure Theorem -/

/-- **Firewall 1 Empirical Humility for Transition Monitors:**
For ANY finite horizon `T` and ANY sound finite-prefix transition monitor `refutes`, a delayed-
recapture stream `fun t => Nat.blt t T` shares the exact `T`-step prefix of the eternally open
stream `fun _ => true`, forcing `refutes` to stay undecided (`false`) on the recapturing stream. -/
theorem transition_firewall1_empirical_humility (T : Nat) (refutes : List Bool → Bool)
    (hSound : ∀ s : Nat → Bool, (∀ t, s t = true) → refutes (streamPrefix T s) = false) :
    streamPrefix T (fun _ => true) = streamPrefix T (fun t => Nat.blt t T) ∧
    ¬ (∀ t, Nat.blt t T = true) ∧
    refutes (streamPrefix T (fun t => Nat.blt t T)) = false := by
  have hW := transition_firewall1_concrete_witness T refutes hSound
  exact ⟨hW.1, hW.2.2.1, hW.2.2.2⟩

/-- **FPC6 Deep-Water 2 Master Closure Theorem (`fpc6_transition_escape_master_closure`):**
Unifies all five requirements of the `FPC6` charter by proof term on fixed non-vacuous witnesses:
1. **Unilateral / Sub-Threshold Impossibility Walls ("Eaten While Leaving") & One-Shot Headroom Wall:**
   - L1 `Nat` unilateral exit (`k = 1 < 3`) crashes below `floor` in 3 steps (`¬ Viability.Kernel`);
   - L1 one-shot switching (`outlay = 8 > headroom = 3`) crashes below `floor`;
   - L2 sub-threshold coalition (`k = 2 < 8 = k*`, `x₀ = 1/5 < 16/21`) suffers positive deficit and
     drains reserve `5` below `floor = 1` in finite steps.
2. **Constructive Safe Transition Bridge (Seedbed + Staged Commitment + `止戈` + Anti-Equivocation):**
   - Seedbed assortment `a = 4/5 > a_crit` drives `x₀ = 1/5` above `16/21` in finite steps, after
     which removing protection (`a → 0`) stays in `Viability.Kernel` forever (hysteresis);
   - `4`-stage conditional commitment lowers `stagedTipping` from `16/21` to `4/9 < 1/2`, keeps L1
     staged ladder inside `Viability.Kernel` & `OpenFuture` where one-shot fails, and contrasts
     against unverified/equivocable stages whose threshold collapses right back to `16/21`.
3. **Anti-Recapture / Non-Totalization Guard:**
   - Closed coalition recaptures eternally while external loss grows (`ClosedCapture.Beyond.closed_locked`);
   - External loss port breaks `Unread`, turns the lock from step `2`, and paired with `zhigeReopeningProcess`
     preserves `OpenFuture` (unlike `grimTriggerWarProcess`).
4. **Finite-Population KMR Stochastic Basin Flip (`δ_0 → δ_10` under Invariant Stage Returns):**
   - Direct escape path from `k ≥ k*` approaches probability `1` (`(1 - ε)^{N-k} → 1`), whereas
     unassisted crossing from `0` vanishes (`ε^{k*} → 0`), and structural interface knobs flip the
     unique KMR stationary limit from `δ_0` to `δ_10` at invariant stage returns.
5. **Dual Firewalls (Firewall 1 & Firewall 2):**
   - Viable transition path is `ParamIndep` and never entails agents *must* take it; finite passing
     logs never certify eternal non-recapture. -/
theorem fpc6_transition_escape_master_closure :
    -- 1. Impossibility walls (L1 unilateral + L1 one-shot + L2 sub-threshold reserve drain)
    (¬ Viability.Kernel (exitProcess concreteExitParams 1)
        (fun r => concreteExitParams.floor ≤ r) 10 ∧
     ¬ Viability.Kernel (oneShotSwitchProcess 8) (fun r => 4 ≤ r) 7 ∧
     (0 < exitDeficit fixedStageCore subcriticalKnobs ((2 : ℝ) / (10 : ℝ)) ∧
      ∃ T : ℕ, subthresholdReserve fixedStageCore subcriticalKnobs subcriticalMatchedSynergy
        5 ((2 : ℝ) / (10 : ℝ)) T < 1)) ∧
    -- 2. Constructive bridge (L1 staged ladder + OpenFuture, L2 seedbed + hysteresis + staged flip + anti-equivocation)
    (Viability.Kernel (stagedLadderProcess concreteStagedLadder)
        (fun st => concreteStagedLadder.floor ≤ st.res ∧
          concreteStagedLadder.floor ≤ st.res - concreteStagedLadder.stepOutlay)
        (ladderInit concreteStagedLadder) ∧
     OpenFuture (stagedLadderProcess concreteStagedLadder)
        (ladderTargets concreteStagedLadder) (ladderInit concreteStagedLadder) ∧
     (∃ T : ℕ,
       let xT := seedbedReplicatorOrbit fixedStageCore subcriticalKnobs (4 / 5) 5 (1 / 5) T
       tippingThreshold fixedStageCore subcriticalKnobs < xT ∧ xT < 1 ∧
       Becoming.Viability.Kernel (OperationalSpace.detProcess (synergyStep subcriticalMatchedSynergy))
         (fun x => xT ≤ x ∧ x < 1) xT) ∧
     stagedTipping fixedStageCore subcriticalKnobs 4 < 1 / 2 ∧
     (((4 : ℝ) * (defectRisk fixedStageCore subcriticalKnobs / (4 : ℝ))) /
       (coopSurplus fixedStageCore subcriticalKnobs +
         (4 : ℝ) * (defectRisk fixedStageCore subcriticalKnobs / (4 : ℝ))) =
       tippingThreshold fixedStageCore subcriticalKnobs)) ∧
    -- 3. Anti-recapture / non-totalization guard
    ((¬ ClosedCapture.Unread
        (ClosedCapture.join RuleCapture.CarrierCounts.select ClosedCapture.Beyond.lossStep)
        ClosedCapture.Beyond.lossRead) ∧
     (∀ r, 1 ≤ r → ¬ RuleCapture.CarrierCounts.favours (ClosedCapture.Beyond.opened (r + 1)).2) ∧
     OpenFuture zhigeReopeningProcess peaceTarget .peace ∧
     ¬ OpenFuture grimTriggerWarProcess peaceTarget .peace) ∧
    -- 4. Stochastic basin crossing & KMR flip (δ_0 → δ_10 under invariant stage returns)
    (Tendsto (fun ε => kmrStationary 10 fixedStageCore subcriticalKnobs ε 0)
        (nhdsWithin 0 (Ioi 0)) (nhds 1) ∧
     Tendsto (fun ε => kmrStationary 10 fixedStageCore supercriticalKnobs ε (Fin.last 10))
        (nhdsWithin 0 (Ioi 0)) (nhds 1) ∧
     Tendsto (fun ε : ℝ => directUpPathProb 10 fixedStageCore supercriticalKnobs ε 2 (10 - 2) (by omega))
        (nhdsWithin 0 (Ioi 0)) (nhds 1)) ∧
    -- 5. Dual Firewalls (Firewall 2 ParamIndep/not_entails + Firewall 1 finite prefix)
    (ViableTransitionBridgeFull concreteFullTransitionBridge ∧
     (¬ ∀ d (choice : Bool), ViableTransitionBridgeFull d → choice = true) ∧
     ∀ (T : Nat) (refutes : List Bool → Bool),
       (∀ s : Nat → Bool, (∀ t, s t = true) → refutes (streamPrefix T s) = false) →
       refutes (streamPrefix T (fun t => Nat.blt t T)) = false) := by
  have hL1Wall := unilateral_exit_eaten_witness
  have hL1Stg := staged_ladder_concrete_separation_witness
  have hAnti := anti_recapture_concrete_separation_witness
  have hL2Sep := concrete_transition_separation_witness
  have hEquiv := unverified_staged_equivocation_collapses_gain fixedStageCore subcriticalKnobs
    (m := 4) (by decide)
  have hSurpOpen : 0 < coopSurplus fixedStageCore supercriticalKnobs := by
    unfold coopSurplus uCC uDC fixedStageCore supercriticalKnobs
    norm_num
  have hFlip := interface_knobs_flip_markov_stationary_limit
  have hCritOpen : criticalCoalitionMass 10 fixedStageCore supercriticalKnobs = 2 := by
    rw [criticalCoalitionMass_eq_kmrResistToCoop]
    exact hFlip.2.2.2.1
  have hStoch := stochastic_basin_crossing_and_kmr_flip 10 2 (by decide)
    fixedStageCore supercriticalKnobs hSurpOpen (by omega) (by decide)
  have hF2 := firewall2_viable_transition_declinable_witness
  exact ⟨⟨hL1Wall.2.2.1, hL1Stg.2.2.2, hL2Sep.2.2.1⟩,
    ⟨hL1Stg.1, hL1Stg.2.2.1, hL2Sep.2.2.2.1.2, hL2Sep.2.2.2.2.1, hEquiv.2⟩,
    ⟨hAnti.2.1, hAnti.2.2.1, hAnti.2.2.2.2.1, hAnti.2.2.2.2.2⟩,
    ⟨hStoch.2.2.2.2.2.1, hStoch.2.2.2.2.2.2, hStoch.2.1⟩,
    ⟨hF2.1, hF2.2.1, fun T refutes hS => (transition_firewall1_empirical_humility T refutes hS).2.2⟩⟩

end TransitionEscape.SynthesisAndFirewalls
