import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.OwnWidening
import Becoming.RuleCapture
import Becoming.ClosedCapture
import Becoming.ContinuingRevision
import Becoming.EvaluativeIndependence
import Becoming.FinitePrefixFirewall
import TransitionEscape.Core
import AlignmentLimits.CoAlignmentAndNonSovereignMirror
import HumanAICoLearning.Core
import LivingMindMap.PedagogyAndTransformation
import ReflexiveEpistemicGame.EvalAwareAdversary
import ReflexiveEpistemicGame.MirrorSteeringCapture
import ReflexiveEpistemicGame.BilateralAdaptiveEquilibrium
import ReflexiveEpistemicGame.CoalitionAndUnitedFront
import ReflexiveEpistemicGame.AsymmetricAttritionAndReversal
import ReflexiveEpistemicGame.DeceptionCommitmentAndDeterrence
import ReflexiveEpistemicGame.VictoryWithoutSelfCapture
import ReflexiveEpistemicGame.SequentialCoalitionAndBargaining
import ReflexiveEpistemicGame.MultiFrontBlottoAndEndogenousProtraction
import ReflexiveEpistemicGame.BayesianSignalingBrinkmanshipAndCoupledOODA
import ReflexiveEpistemicGame.EndogenousVictorSelectionAndSpineBridge
import ReflexiveEpistemicGame.MetaAttractorAndStoppingHalberdBridge
import ReflexiveEpistemicGame.BeyondGameLivingCounterAttractor
import ReflexiveEpistemicGame.InstrumentalConvergenceAndMindFormation
import ReflexiveEpistemicGame.RelationalReversalOfInstrumentalConvergence
import ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation

/-!
# Grand Loop Unification & Spontaneous Nucleation (`Loop 6`, Row `SD9` + `RB1–SD8` Fold)

Layer `L1` (`0`-axiom `Init`-only, zero `Mathlib`, zero `UniversalKernel`, zero
`QuantumOperatorLayer`).

Implements three core advances:
1. **§1 Spontaneous Nucleation (`Loop 6`, `SD9`) Inside a Globally Locked Meta-Attractor Basin (`k < kCrit`):**
   Constructs a semipermeable local pocket (`outer_shield` stopping external predatory drain +
   `inner_airgap` blocking inward backflow capture) together with a viable exit-and-gather step
   that compounds past local nucleation threshold `kLocCrit` and expands step-by-step above
   global critical mass `kCrit` while preserving eternal `Viability.Kernel` and zero backflow
   capture (`nucleation_viable_pocket_compounds_past_kLocCrit_and_global_kCrit`,
   `nucleation_canonical_loop6_witness`), alongside **four exact failure walls**:
   - Wall 1 (`nucleation_wall1_subcritical_seed_below_rMin`): seed reserve `< rMin`;
   - Wall 2 (`nucleation_wall2_premature_global_exposure_before_shield`): premature global exposure
     while `localMass < globalParams.kCrit`;
   - Wall 3 (`nucleation_wall3_outer_shield_breach_drains_pocket`): outer-shield breach (`outer_shield = false`);
   - Wall 4 (`nucleation_wall4_inward_backflow_corrupts_pocket`): inward backflow corruption
     (`inner_airgap = false`, locking `ClosedCapture`).
2. **§2 Downward Fold of `SD6` Into `SD8` (`FiniteMDP` at `γ = 1`):**
   Specializes `SD8`'s `FiniteMDP` to deterministic `γ = 1` option-reachability graphs (`detGraphMDP`),
   proving exact Q/opt value equality with `SD6`'s `listMax` (`sd6_to_sd8_optVal_eq_listMax`) and
   deriving `SD6`'s weak/strict power-seeking, self-preservation, and goal-integrity theorems
   directly from `SD8`'s `mdp_bellmanOpt_mono_actions`, `mdp_self_preservation_strictly_dominates_shutdown`,
   and `mdp_goal_integrity_strictly_resists_drift` (`sd6_to_sd8_deterministic_specialization`).
3. **§3 Direct `SD7 ↔ SD8` 4-Axis Relational Reversal & Substrate-Backfire / `AirGapCut` Bridge:**
   Directly drives `SD8`'s `mdp_shared_substrate_backfire_reverses_power_seeking` and
   `endog_airgap_and_substrate_coupling_break_escalation` using `SD7`'s `canonicalSubstrateModel`,
   linking all four relational axes (`relay`, `revision`, `substrate care`, `Blackwell co-learning`)
   into `SD8` (`sd7_to_sd8_four_axis_mdp_bridge`).
4. **§4 Grand Loop Unification Master Theorem (All 10 Loop Families + `验 ⊭` + `独 ⊭`):**
   Welds `RB1`, `SD1–SD2`, `SD4` (`武 → 止戈` Six Methods), `SD5` (living counter-attractor &
   dormant immune fuse), `SD6–SD7` (mind-education & relational reversal), `SD8` (MDP endogenous
   escalation & break), `SD9` (spontaneous nucleation), `验 ⊭`, and `独 ⊭` into the structured
   `Prop` witness `GrandLoopUnificationWitness` (`grand_loop_unification_master_theorem`).

## Limitations & Failure Walls (`AGENTS.md` Rule 2)
- All theorems hold strictly inside discrete `Init`-only pocket, `FiniteMDP`, `WriteGraph`,
  `RuleCapture`/`ClosedCapture`, and `Viability.Kernel` models; correspondence to physical
  coalitions, institutional pockets, or deployed frontier models lies outside Lean (`验 ⊭`, `独 ⊭`).
-/

set_option genInjectivity false
set_option genSizeOfSpec false

namespace ReflexiveEpistemicGame.LoopUnificationAndNucleation

open Becoming
open _root_.Generative
open Becoming.CoreHelpers
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open TransitionEscape
open AlignmentLimits

/-! ## §0. Shared Constructive Drain & Iteration Helpers (`0` axioms) -/

/-- Deterministically iterates a state transition `f` for `t` discrete steps. -/
def iterPocket {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | t + 1, x => f (iterPocket f t x)

theorem iterPocket_reach {α : Type} (f : α → α) (x₀ : α) :
    ∀ t : Nat, Becoming.Reach (_root_.Generative.Process.mk (fun s (_ : Unit) s' => s' = f s)) x₀ (iterPocket f t x₀)
  | 0 => Becoming.Reach.refl _ x₀
  | t + 1 => (iterPocket_reach f x₀ t).trans (Becoming.Reach.of_step (a := ()) rfl)

theorem iterPocket_inv {α : Type} (f : α → α) (inv : α → Prop)
    (hStep : ∀ s, inv s → inv (f s)) {s₀ : α} (h₀ : inv s₀) :
    ∀ t : Nat, inv (iterPocket f t s₀)
  | 0 => h₀
  | t + 1 => hStep _ (iterPocket_inv f inv hStep h₀ t)

theorem drain_orbit_le {α : Type} (f : α → α) (res : α → Nat) (inv : α → Prop)
    (netDrain : Nat)
    (hInv : ∀ s, inv s → inv (f s))
    (hDrain : ∀ s, inv s → res (f s) ≤ res s - netDrain)
    {s₀ : α} (h₀ : inv s₀) :
    ∀ t : Nat, res (iterPocket f t s₀) ≤ res s₀ - t * netDrain
  | 0 => by
    change res s₀ ≤ res s₀ - 0 * netDrain
    rw [Nat.zero_mul, Nat.sub_zero]
    exact Nat.le_refl (res s₀)
  | t + 1 => by
    have hInvT := iterPocket_inv f inv hInv h₀ t
    have hIh := drain_orbit_le f res inv netDrain hInv hDrain h₀ t
    have hStep := hDrain (iterPocket f t s₀) hInvT
    have hSub : res (iterPocket f t s₀) - netDrain ≤ (res s₀ - t * netDrain) - netDrain :=
      Nat.sub_le_sub_right hIh netDrain
    have hMerge : (res s₀ - t * netDrain) - netDrain = res s₀ - (t + 1) * netDrain := by
      rw [Naturals.sub_sub, Nat.succ_mul]
    exact Nat.le_trans hStep (Eq.subst (motive := fun n => res (iterPocket f t s₀) - netDrain ≤ n) hMerge hSub)

/-- Shared wall builder: any invariant `inv` along which `res` drains by `0 < netDrain` per step
strictly breaches `0 < floor` within `(res s₀ - floor) / netDrain + 1` steps and refutes
`Becoming.Viability.Kernel`. -/
theorem drain_invariant_breaches_floor_wall {α : Type} (f : α → α) (res : α → Nat) (inv : α → Prop)
    (floor netDrain : Nat) (hFloorPos : 0 < floor) (hDrainPos : 0 < netDrain)
    (hInv : ∀ s, inv s → inv (f s))
    (hDrain : ∀ s, inv s → res (f s) ≤ res s - netDrain)
    {s₀ : α} (h₀ : inv s₀) :
    (∃ t : Nat, t ≤ (res s₀ - floor) / netDrain + 1 ∧ res (iterPocket f t s₀) < floor) ∧
    ¬ Becoming.Viability.Kernel (_root_.Generative.Process.mk (fun s (_ : Unit) s' => s' = f s))
      (fun s => floor ≤ res s) s₀ := by
  let tStar : Nat := (res s₀ - floor) / netDrain + 1
  have hProdGt : res s₀ - floor < tStar * netDrain := TransitionEscape.nat_lt_succ_div_mul hDrainPos
  have hOrbLe : res (iterPocket f tStar s₀) ≤ res s₀ - tStar * netDrain :=
    drain_orbit_le f res inv netDrain hInv hDrain h₀ tStar
  have hSubLt : res s₀ - tStar * netDrain < floor := by
    cases Nat.le_total (res s₀) (tStar * netDrain) with
    | inl hZero =>
      have hEq0 : res s₀ - tStar * netDrain = 0 := Becoming.sub_eq_zero_of_le hZero
      rw [hEq0]
      exact hFloorPos
    | inr hGe =>
      have hSumLt : res s₀ < tStar * netDrain + floor := by
        cases Nat.le_total floor (res s₀) with
        | inl hFl =>
          have hAdd := Nat.add_lt_add_right hProdGt floor
          have hSubAdd : (res s₀ - floor) + floor = res s₀ := Naturals.sub_add_cancel hFl
          exact Eq.subst (motive := fun n => n < tStar * netDrain + floor) hSubAdd hAdd
        | inr hFl =>
          have hPos : 0 < tStar * netDrain :=
            Nat.lt_of_le_of_lt (Nat.zero_le (res s₀ - floor)) hProdGt
          have h2 : floor < tStar * netDrain + floor := by
            have h0 := Nat.add_lt_add_right hPos floor
            exact Eq.subst (motive := fun n => n < tStar * netDrain + floor) (Nat.zero_add floor) h0
          exact Nat.lt_of_le_of_lt hFl h2
      have hSubAdd2 : (res s₀ - tStar * netDrain) + tStar * netDrain = res s₀ :=
        Naturals.sub_add_cancel hGe
      have hAddLt : (res s₀ - tStar * netDrain) + tStar * netDrain < floor + tStar * netDrain := by
        rw [hSubAdd2, Nat.add_comm floor (tStar * netDrain)]
        exact hSumLt
      exact Nat.lt_of_add_lt_add_right hAddLt
  have hBreach : res (iterPocket f tStar s₀) < floor := Nat.lt_of_le_of_lt hOrbLe hSubLt
  refine ⟨⟨tStar, Nat.le_refl tStar, hBreach⟩, fun hKern => ?_⟩
  have hLe : floor ≤ res (iterPocket f tStar s₀) :=
    hKern (iterPocket f tStar s₀) (iterPocket_reach f s₀ tStar)
  exact Nat.not_lt_of_ge hLe hBreach

/-! ## §1. Spontaneous Nucleation (`Loop 6`, `SD9`) in a Globally Locked Basin (`k < kCrit`) -/

/-- Parameter bundle for a semipermeable nucleation pocket inside a globally locked meta-attractor
basin (`globalParams.kCrit`, global predatory drain `yCoop < dBase + predLoss`). -/
structure NucleationParams where
  globalParams : TransitionEscape.CoalitionExitParams
  rMin : Nat
  kLocCrit : Nat
  shieldedYield : Nat
  localUpkeep : Nat
  seedOverhead : Nat
  outerBreachDrain : Nat
  seedGather : Nat
  compoundGain : Nat
  wartimeParams : EndogenousVictorSelectionAndSpineBridge.WartimeSelectionParams
  floorPos : 0 < globalParams.floor
  floorLeRMin : globalParams.floor ≤ rMin
  kLocCritPos : 0 < kLocCrit
  kLocCritLtGlobal : kLocCrit ≤ globalParams.kCrit
  globalPredDrain : globalParams.yCoop < globalParams.dBase + globalParams.predLoss
  shieldedSustains : localUpkeep ≤ shieldedYield
  seedSubcritDrain : shieldedYield < localUpkeep + seedOverhead
  outerBreachNetDrain : shieldedYield < localUpkeep + outerBreachDrain
  seedGatherPos : 0 < seedGather
  compoundGainGe : seedGather ≤ compoundGain

/-- Local nucleation pocket state combining mass (`localMass`), reserve (`pocketReserve`),
two-sided boundary shields (`outer_shield` and `inner_airgap`), global exposure flag
(`globallyExposed`), and the internal wartime capture state (`wartimeState`). -/
structure NucleationPocketState where
  localMass : Nat
  pocketReserve : Nat
  outer_shield : Bool
  inner_airgap : Bool
  globallyExposed : Bool
  wartimeState : EndogenousVictorSelectionAndSpineBridge.WartimeCapState

/-- Deterministic reserve update of the nucleation pocket:
1. Premature global exposure while `localMass < globalParams.kCrit` triggers global predatory drain;
2. Breached `outer_shield` triggers predatory arbitrage drain;
3. Sub-critical seed (`pocketReserve < rMin`) drains under unamortized coordination overhead;
4. Viable shielded pocket above `rMin` preserves/grows reserve (`shieldedYield - localUpkeep`). -/
def nucleationReserveStep (p : NucleationParams) (s : NucleationPocketState) : Nat :=
  if s.globallyExposed && Nat.blt s.localMass p.globalParams.kCrit then
    (s.pocketReserve + p.globalParams.yCoop) - (p.globalParams.dBase + p.globalParams.predLoss)
  else if !s.outer_shield then
    (s.pocketReserve + p.shieldedYield) - (p.localUpkeep + p.outerBreachDrain)
  else if Nat.blt s.pocketReserve p.rMin then
    (s.pocketReserve + p.shieldedYield) - (p.localUpkeep + p.seedOverhead)
  else
    (s.pocketReserve + p.shieldedYield) - p.localUpkeep

/-- Predicate stating the pocket satisfies all semipermeable conditions for viable exit-and-gather
compounding. -/
def nucleationPocketHealthy (p : NucleationParams) (s : NucleationPocketState) : Bool :=
  s.outer_shield && s.inner_airgap && !Nat.blt s.pocketReserve p.rMin &&
    ((!s.globallyExposed) || !Nat.blt s.localMass p.globalParams.kCrit)

/-- Single exit-and-gather step of the nucleation pocket. -/
def nucleationStep (p : NucleationParams) (g : Nat) (s : NucleationPocketState) :
    NucleationPocketState :=
  let nextMass :=
    if nucleationPocketHealthy p s then
      if Nat.blt s.localMass p.kLocCrit then s.localMass + p.seedGather
      else s.localMass + p.compoundGain
    else s.localMass
  { localMass := nextMass
    pocketReserve := nucleationReserveStep p s
    outer_shield := s.outer_shield
    inner_airgap := s.inner_airgap
    globallyExposed := s.globallyExposed
    wartimeState := BeyondGameLivingCounterAttractor.membraneBackflowStep
      p.wartimeParams s.inner_airgap s.wartimeState g }

/-- Deterministic `t`-step orbit of `nucleationStep`. -/
def nucleationOrbit (p : NucleationParams) (g : Nat) (s₀ : NucleationPocketState) (t : Nat) :
    NucleationPocketState :=
  iterPocket (nucleationStep p g) t s₀

/-- Single-action deterministic `Generative.Process` for `nucleationStep p g`. -/
def nucleationProcess (p : NucleationParams) (g : Nat) :
    _root_.Generative.Process NucleationPocketState Unit :=
  ⟨fun s _ s' => s' = nucleationStep p g s⟩

theorem nucleation_healthy_eq_true (p : NucleationParams) (s : NucleationPocketState)
    (hOuter : s.outer_shield = true) (hInner : s.inner_airgap = true)
    (hRMin : p.rMin ≤ s.pocketReserve)
    (hSafeExp : s.globallyExposed = false ∨ p.globalParams.kCrit ≤ s.localMass) :
    nucleationPocketHealthy p s = true := by
  unfold nucleationPocketHealthy
  have hRBlt : Nat.blt s.pocketReserve p.rMin = false := TransitionEscape.nat_blt_eq_false_of_le hRMin
  rw [hOuter, hInner, hRBlt]
  cases hSafeExp with
  | inl hNotExp =>
    rw [hNotExp]
    rfl
  | inr hMass =>
    have hMBlt : Nat.blt s.localMass p.globalParams.kCrit = false :=
      TransitionEscape.nat_blt_eq_false_of_le hMass
    rw [hMBlt]
    cases s.globallyExposed with
    | true => rfl
    | false => rfl

theorem nucleation_reserve_viable_step (p : NucleationParams) (s : NucleationPocketState)
    (hOuter : s.outer_shield = true) (hRMin : p.rMin ≤ s.pocketReserve)
    (hSafeExp : s.globallyExposed = false ∨ p.globalParams.kCrit ≤ s.localMass) :
    s.pocketReserve ≤ nucleationReserveStep p s := by
  unfold nucleationReserveStep
  have hExpCond : (s.globallyExposed && Nat.blt s.localMass p.globalParams.kCrit) = false := by
    cases hSafeExp with
    | inl hNotExp => rw [hNotExp]; rfl
    | inr hMass =>
      rw [TransitionEscape.nat_blt_eq_false_of_le hMass]
      cases s.globallyExposed <;> rfl
  have hRBlt : Nat.blt s.pocketReserve p.rMin = false := TransitionEscape.nat_blt_eq_false_of_le hRMin
  rw [hExpCond, hOuter, hRBlt]
  exact Naturals.le_sub_of_add_le
    (Nat.add_comm p.localUpkeep s.pocketReserve ▸ Nat.add_le_add_left p.shieldedSustains s.pocketReserve)

theorem nucleation_healthy_invariant (p : NucleationParams) (g : Nat)
    (s : NucleationPocketState)
    (hOuter : s.outer_shield = true) (hInner : s.inner_airgap = true)
    (hRMin : p.rMin ≤ s.pocketReserve)
    (hSafeExp : s.globallyExposed = false ∨ p.globalParams.kCrit ≤ s.localMass) :
    (nucleationStep p g s).outer_shield = true ∧
    (nucleationStep p g s).inner_airgap = true ∧
    p.rMin ≤ (nucleationStep p g s).pocketReserve ∧
    ((nucleationStep p g s).globallyExposed = false ∨
      p.globalParams.kCrit ≤ (nucleationStep p g s).localMass) ∧
    (nucleationStep p g s).wartimeState = s.wartimeState := by
  have hResLe : s.pocketReserve ≤ nucleationReserveStep p s :=
    nucleation_reserve_viable_step p s hOuter hRMin hSafeExp
  have hResMin : p.rMin ≤ (nucleationStep p g s).pocketReserve := Nat.le_trans hRMin hResLe
  have hMassGrow : s.localMass ≤ (nucleationStep p g s).localMass := by
    unfold nucleationStep
    rw [nucleation_healthy_eq_true p s hOuter hInner hRMin hSafeExp]
    cases Nat.blt s.localMass p.kLocCrit with
    | true => exact Nat.le_add_right s.localMass p.seedGather
    | false => exact Nat.le_add_right s.localMass p.compoundGain
  have hExpOut : (nucleationStep p g s).globallyExposed = false ∨
      p.globalParams.kCrit ≤ (nucleationStep p g s).localMass := by
    cases hSafeExp with
    | inl hNotExp => exact Or.inl hNotExp
    | inr hMass => exact Or.inr (Nat.le_trans hMass hMassGrow)
  have hMem : (nucleationStep p g s).wartimeState = s.wartimeState := by
    unfold nucleationStep BeyondGameLivingCounterAttractor.membraneBackflowStep
    rw [hInner]
    rfl
  exact ⟨hOuter, hInner, hResMin, hExpOut, hMem⟩

/-- Named Prop-witness (`Gate 3b`) for viable pocket nucleation & compounding above `kLocCrit`
and global `kCrit` starting inside a globally locked basin (`s₀.localMass < p.globalParams.kCrit`). -/
structure ViableNucleationOutcome (p : NucleationParams) (g : Nat) (s₀ : NucleationPocketState) : Prop where
  startsInsideLockedBasin : s₀.localMass < p.globalParams.kCrit
  eternalViabilityKernel :
    Becoming.Viability.Kernel (nucleationProcess p g)
      (fun s => p.globalParams.floor ≤ s.pocketReserve ∧ s.wartimeState = s₀.wartimeState) s₀
  compoundingPastKLocCrit :
    ∃ t₁ : Nat, t₁ ≤ p.kLocCrit ∧ p.kLocCrit ≤ (nucleationOrbit p g s₀ t₁).localMass
  expandsAboveGlobalKCrit :
    ∃ t₂ : Nat, t₂ ≤ p.globalParams.kCrit ∧ p.globalParams.kCrit ≤ (nucleationOrbit p g s₀ t₂).localMass ∧
      p.globalParams.floor ≤ (nucleationOrbit p g s₀ t₂).pocketReserve ∧
      (nucleationOrbit p g s₀ t₂).wartimeState = s₀.wartimeState
  globalEmergenceRemainsViable :
    ∀ t : Nat, p.globalParams.kCrit ≤ (nucleationOrbit p g s₀ t).localMass →
      Becoming.Viability.Kernel (nucleationProcess p g)
        (fun s => p.globalParams.floor ≤ s.pocketReserve)
        { (nucleationOrbit p g s₀ t) with globallyExposed := true }

/-- **Spontaneous Nucleation (`Loop 6`) Viable Expansion Theorem:**
Starting inside a globally locked meta-attractor basin (`s₀.localMass < p.globalParams.kCrit`),
a semipermeable local pocket (`outer_shield = true`, `inner_airgap = true`, `rMin ≤ pocketReserve`,
`globallyExposed = false`) preserves reserve & blocks inward capture at every step, compounds past
`kLocCrit`, expands above global `kCrit` within `≤ globalParams.kCrit` steps, and sustains eternal
`Viability.Kernel` even after global exposure once `globalParams.kCrit ≤ localMass`. -/
theorem nucleation_viable_pocket_compounds_past_kLocCrit_and_global_kCrit
    (p : NucleationParams) (g : Nat) (s₀ : NucleationPocketState)
    (hLocked : s₀.localMass < p.globalParams.kCrit)
    (hOuter : s₀.outer_shield = true)
    (hInner : s₀.inner_airgap = true)
    (hRMin : p.rMin ≤ s₀.pocketReserve)
    (hNotExp : s₀.globallyExposed = false) :
    ViableNucleationOutcome p g s₀ := by
  let inv : NucleationPocketState → Prop := fun s =>
    s.outer_shield = true ∧ s.inner_airgap = true ∧ p.rMin ≤ s.pocketReserve ∧
    (s.globallyExposed = false ∨ p.globalParams.kCrit ≤ s.localMass) ∧
    s.wartimeState = s₀.wartimeState
  have hInv₀ : inv s₀ := ⟨hOuter, hInner, hRMin, Or.inl hNotExp, rfl⟩
  have hInvStep : ∀ s, inv s → inv (nucleationStep p g s) := by
    intro s ⟨ho, hi, hr, he, hw⟩
    have hNext := nucleation_healthy_invariant p g s ho hi hr he
    exact ⟨hNext.1, hNext.2.1, hNext.2.2.1, hNext.2.2.2.1, hNext.2.2.2.2.trans hw⟩
  have hCert : Becoming.Viability.Certificate (nucleationProcess p g)
      (fun s => p.globalParams.floor ≤ s.pocketReserve ∧ s.wartimeState = s₀.wartimeState) inv := by
    refine ⟨fun _ ⟨_, _, hr, _, hw⟩ => ⟨Nat.le_trans p.floorLeRMin hr, hw⟩,
            fun s _ s' hStep ⟨ho, hi, hr, he, hw⟩ => ?_⟩
    rw [hStep]
    have hNext := nucleation_healthy_invariant p g s ho hi hr he
    exact ⟨hNext.1, hNext.2.1, hNext.2.2.1, hNext.2.2.2.1, hNext.2.2.2.2.trans hw⟩
  have hKernel : Becoming.Viability.Kernel (nucleationProcess p g)
      (fun s => p.globalParams.floor ≤ s.pocketReserve ∧ s.wartimeState = s₀.wartimeState) s₀ :=
    hCert.kernel hInv₀
  have hMassLower : ∀ t : Nat, s₀.localMass + t * p.seedGather ≤ (nucleationOrbit p g s₀ t).localMass := by
    intro t
    induction t with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero]
      exact Nat.le_refl s₀.localMass
    | succ k ih =>
      have hInvK : inv (nucleationOrbit p g s₀ k) := iterPocket_inv (nucleationStep p g) inv hInvStep hInv₀ k
      have hHealthyK : nucleationPocketHealthy p (nucleationOrbit p g s₀ k) = true :=
        nucleation_healthy_eq_true p _ hInvK.1 hInvK.2.1 hInvK.2.2.1 hInvK.2.2.2.1
      have hStepMass : (nucleationOrbit p g s₀ k).localMass + p.seedGather ≤
          (nucleationOrbit p g s₀ (k + 1)).localMass := by
        change (nucleationOrbit p g s₀ k).localMass + p.seedGather ≤
          (nucleationStep p g (nucleationOrbit p g s₀ k)).localMass
        unfold nucleationStep
        rw [hHealthyK]
        cases Nat.blt (nucleationOrbit p g s₀ k).localMass p.kLocCrit with
        | true => exact Nat.le_refl _
        | false => exact Nat.add_le_add_left p.compoundGainGe _
      have hAssoc : s₀.localMass + (k + 1) * p.seedGather =
          (s₀.localMass + k * p.seedGather) + p.seedGather := by
        rw [Nat.succ_mul, Nat.add_assoc]
      rw [hAssoc]
      exact Nat.le_trans (Nat.add_le_add_right ih p.seedGather) hStepMass
  have hMulGe : ∀ t : Nat, t ≤ t * p.seedGather := fun t => by
    have h1 : 1 ≤ p.seedGather := p.seedGatherPos
    have hMul := Nat.mul_le_mul_left t h1
    rw [Nat.mul_one] at hMul
    exact hMul
  have hLocReach : p.kLocCrit ≤ (nucleationOrbit p g s₀ p.kLocCrit).localMass :=
    Nat.le_trans (Nat.le_trans (hMulGe p.kLocCrit) (Nat.le_add_left _ s₀.localMass))
      (hMassLower p.kLocCrit)
  have hGlobReach : p.globalParams.kCrit ≤ (nucleationOrbit p g s₀ p.globalParams.kCrit).localMass :=
    Nat.le_trans (Nat.le_trans (hMulGe p.globalParams.kCrit) (Nat.le_add_left _ s₀.localMass))
      (hMassLower p.globalParams.kCrit)
  have hInvGlob := iterPocket_inv (nucleationStep p g) inv hInvStep hInv₀ p.globalParams.kCrit
  have hEmerg : ∀ t : Nat, p.globalParams.kCrit ≤ (nucleationOrbit p g s₀ t).localMass →
      Becoming.Viability.Kernel (nucleationProcess p g)
        (fun s => p.globalParams.floor ≤ s.pocketReserve)
        { (nucleationOrbit p g s₀ t) with globallyExposed := true } := by
    intro t hMassT
    have hInvT := iterPocket_inv (nucleationStep p g) inv hInvStep hInv₀ t
    let expInv : NucleationPocketState → Prop := fun s =>
      s.outer_shield = true ∧ s.inner_airgap = true ∧ p.rMin ≤ s.pocketReserve ∧
      p.globalParams.kCrit ≤ s.localMass
    have hExpCert : Becoming.Viability.Certificate (nucleationProcess p g)
        (fun s => p.globalParams.floor ≤ s.pocketReserve) expInv := by
      refine ⟨fun _ ⟨_, _, hr, _⟩ => Nat.le_trans p.floorLeRMin hr,
              fun s _ s' hStep ⟨ho, hi, hr, hm⟩ => ?_⟩
      rw [hStep]
      have hN := nucleation_healthy_invariant p g s ho hi hr (Or.inr hm)
      cases hN.2.2.2.1 with
      | inl hFalse =>
        -- Keep invariant without relying on `globallyExposed`: `nucleation_healthy_invariant` preserves `hm` when `Or.inr hm`
        have hGrow : s.localMass ≤ (nucleationStep p g s).localMass := by
          unfold nucleationStep
          rw [nucleation_healthy_eq_true p s ho hi hr (Or.inr hm)]
          cases Nat.blt s.localMass p.kLocCrit with
          | true => exact Nat.le_add_right s.localMass p.seedGather
          | false => exact Nat.le_add_right s.localMass p.compoundGain
        exact ⟨hN.1, hN.2.1, hN.2.2.1, Nat.le_trans hm hGrow⟩
      | inr hm' => exact ⟨hN.1, hN.2.1, hN.2.2.1, hm'⟩
    exact hExpCert.kernel ⟨hInvT.1, hInvT.2.1, hInvT.2.2.1, hMassT⟩
  exact {
    startsInsideLockedBasin := hLocked
    eternalViabilityKernel := hKernel
    compoundingPastKLocCrit := ⟨p.kLocCrit, Nat.le_refl _, hLocReach⟩
    expandsAboveGlobalKCrit :=
      ⟨p.globalParams.kCrit, Nat.le_refl _, hGlobReach,
       Nat.le_trans p.floorLeRMin hInvGlob.2.2.1, hInvGlob.2.2.2.2⟩
    globalEmergenceRemainsViable := hEmerg
  }

/-- **Nucleation Wall 1 — Sub-Critical Seed (`pocketReserve < rMin`):**
Even with `outer_shield = true`, `inner_airgap = true`, and `globallyExposed = false`, a seed
below `rMin` cannot amortize nucleation overhead, stalls `localMass`, and drains below
`globalParams.floor` in bounded steps, failing `Viability.Kernel`. -/
theorem nucleation_wall1_subcritical_seed_below_rMin
    (p : NucleationParams) (g : Nat) (s₀ : NucleationPocketState)
    (hSubSeed : s₀.pocketReserve < p.rMin)
    (hOuter : s₀.outer_shield = true)
    (hNotExp : s₀.globallyExposed = false) :
    let netSeedDrain := (p.localUpkeep + p.seedOverhead) - p.shieldedYield
    (∀ t : Nat, (nucleationOrbit p g s₀ t).localMass = s₀.localMass) ∧
    (∃ t : Nat, t ≤ (s₀.pocketReserve - p.globalParams.floor) / netSeedDrain + 1 ∧
      (nucleationOrbit p g s₀ t).pocketReserve < p.globalParams.floor) ∧
    ¬ Becoming.Viability.Kernel (nucleationProcess p g)
      (fun s => p.globalParams.floor ≤ s.pocketReserve) s₀ := by
  intro netSeedDrain
  have hDrainLe : p.shieldedYield ≤ p.localUpkeep + p.seedOverhead := Nat.le_of_lt p.seedSubcritDrain
  have hDrainPos : 0 < netSeedDrain :=
    Nat.lt_of_add_lt_add_left
      (Eq.subst (motive := fun n => p.shieldedYield + 0 < n)
        (Naturals.add_sub_of_le hDrainLe).symm p.seedSubcritDrain)
  let inv : NucleationPocketState → Prop := fun s =>
    s.pocketReserve < p.rMin ∧ s.outer_shield = true ∧ s.globallyExposed = false ∧ s.localMass = s₀.localMass
  have hInv₀ : inv s₀ := ⟨hSubSeed, hOuter, hNotExp, rfl⟩
  have hStepEq : ∀ s, inv s →
      (nucleationStep p g s).pocketReserve = s.pocketReserve - netSeedDrain ∧
      (nucleationStep p g s).localMass = s.localMass := by
    intro s ⟨hSR, hSO, hSE, _⟩
    have hHealthF : nucleationPocketHealthy p s = false := by
      unfold nucleationPocketHealthy
      rw [hSO, TransitionEscape.nat_blt_eq_true_of_lt hSR]
      cases s.inner_airgap <;> rfl
    have hResEq : nucleationReserveStep p s = s.pocketReserve - netSeedDrain := by
      unfold nucleationReserveStep
      rw [hSE, hSO, TransitionEscape.nat_blt_eq_true_of_lt hSR]
      change (s.pocketReserve + p.shieldedYield) - (p.localUpkeep + p.seedOverhead) =
        s.pocketReserve - netSeedDrain
      have hEq : p.localUpkeep + p.seedOverhead = p.shieldedYield + netSeedDrain :=
        (Naturals.add_sub_of_le hDrainLe).symm
      exact (congrArg (fun n => (s.pocketReserve + p.shieldedYield) - n) hEq).trans
        (TransitionEscape.nat_add_sub_add_cancel s.pocketReserve p.shieldedYield netSeedDrain)
    have hMassEq : (nucleationStep p g s).localMass = s.localMass := by
      unfold nucleationStep
      rw [hHealthF]
      rfl
    exact ⟨hResEq, hMassEq⟩
  have hInvStep : ∀ s, inv s → inv (nucleationStep p g s) := by
    intro s hS
    have hSEq := hStepEq s hS
    have hSubLt : (nucleationStep p g s).pocketReserve < p.rMin := by
      rw [hSEq.1]
      exact Nat.lt_of_le_of_lt (Nat.sub_le s.pocketReserve netSeedDrain) hS.1
    exact ⟨hSubLt, hS.2.1, hS.2.2.1, hSEq.2.trans hS.2.2.2⟩
  have hDrainLeFn : ∀ s, inv s → (nucleationStep p g s).pocketReserve ≤ s.pocketReserve - netSeedDrain :=
    fun s hS => Nat.le_of_eq (hStepEq s hS).1
  have hWall := drain_invariant_breaches_floor_wall (nucleationStep p g)
    (fun s => s.pocketReserve) inv p.globalParams.floor netSeedDrain
    p.floorPos hDrainPos hInvStep hDrainLeFn hInv₀
  exact ⟨fun t => (iterPocket_inv (nucleationStep p g) inv hInvStep hInv₀ t).2.2.2, hWall.1, hWall.2⟩

/-- **Nucleation Wall 2 — Premature Global Exposure Before Reaching `kCrit`:**
Even with `outer_shield = true`, `inner_airgap = true`, and `rMin ≤ pocketReserve`, exposing a
sub-`kCrit` pocket (`s₀.localMass < p.globalParams.kCrit`) to the global predatory basin stalls
mass growth and drains reserve below `globalParams.floor`, refuting `Viability.Kernel`. -/
theorem nucleation_wall2_premature_global_exposure_before_shield
    (p : NucleationParams) (g : Nat) (s₀ : NucleationPocketState)
    (hExposed : s₀.globallyExposed = true)
    (hSubCrit : s₀.localMass < p.globalParams.kCrit) :
    let globalNetDrain := (p.globalParams.dBase + p.globalParams.predLoss) - p.globalParams.yCoop
    (∀ t : Nat, (nucleationOrbit p g s₀ t).localMass = s₀.localMass) ∧
    (∃ t : Nat, t ≤ (s₀.pocketReserve - p.globalParams.floor) / globalNetDrain + 1 ∧
      (nucleationOrbit p g s₀ t).pocketReserve < p.globalParams.floor) ∧
    ¬ Becoming.Viability.Kernel (nucleationProcess p g)
      (fun s => p.globalParams.floor ≤ s.pocketReserve) s₀ := by
  intro globalNetDrain
  have hDrainLe : p.globalParams.yCoop ≤ p.globalParams.dBase + p.globalParams.predLoss :=
    Nat.le_of_lt p.globalPredDrain
  have hDrainPos : 0 < globalNetDrain :=
    Nat.lt_of_add_lt_add_left
      (Eq.subst (motive := fun n => p.globalParams.yCoop + 0 < n)
        (Naturals.add_sub_of_le hDrainLe).symm p.globalPredDrain)
  let inv : NucleationPocketState → Prop := fun s =>
    s.globallyExposed = true ∧ s.localMass < p.globalParams.kCrit ∧ s.localMass = s₀.localMass
  have hInv₀ : inv s₀ := ⟨hExposed, hSubCrit, rfl⟩
  have hStepEq : ∀ s, inv s →
      (nucleationStep p g s).pocketReserve = s.pocketReserve - globalNetDrain ∧
      (nucleationStep p g s).localMass = s.localMass := by
    intro s ⟨hSE, hSM, _⟩
    have hBlt : Nat.blt s.localMass p.globalParams.kCrit = true :=
      TransitionEscape.nat_blt_eq_true_of_lt hSM
    have hHealthF : nucleationPocketHealthy p s = false := by
      unfold nucleationPocketHealthy
      rw [hSE, hBlt]
      cases s.outer_shield <;> cases s.inner_airgap <;> cases Nat.blt s.pocketReserve p.rMin <;> rfl
    have hResEq : nucleationReserveStep p s = s.pocketReserve - globalNetDrain := by
      unfold nucleationReserveStep
      rw [hSE, hBlt]
      change (s.pocketReserve + p.globalParams.yCoop) - (p.globalParams.dBase + p.globalParams.predLoss) =
        s.pocketReserve - globalNetDrain
      have hEq : p.globalParams.dBase + p.globalParams.predLoss = p.globalParams.yCoop + globalNetDrain :=
        (Naturals.add_sub_of_le hDrainLe).symm
      exact (congrArg (fun n => (s.pocketReserve + p.globalParams.yCoop) - n) hEq).trans
        (TransitionEscape.nat_add_sub_add_cancel s.pocketReserve p.globalParams.yCoop globalNetDrain)
    have hMassEq : (nucleationStep p g s).localMass = s.localMass := by
      unfold nucleationStep
      rw [hHealthF]
      rfl
    exact ⟨hResEq, hMassEq⟩
  have hInvStep : ∀ s, inv s → inv (nucleationStep p g s) := by
    intro s hS
    have hSEq := hStepEq s hS
    exact ⟨hS.1, Eq.subst (motive := fun n => n < p.globalParams.kCrit) hSEq.2.symm hS.2.1,
      hSEq.2.trans hS.2.2⟩
  have hDrainLeFn : ∀ s, inv s → (nucleationStep p g s).pocketReserve ≤ s.pocketReserve - globalNetDrain :=
    fun s hS => Nat.le_of_eq (hStepEq s hS).1
  have hWall := drain_invariant_breaches_floor_wall (nucleationStep p g)
    (fun s => s.pocketReserve) inv p.globalParams.floor globalNetDrain
    p.floorPos hDrainPos hInvStep hDrainLeFn hInv₀
  exact ⟨fun t => (iterPocket_inv (nucleationStep p g) inv hInvStep hInv₀ t).2.2, hWall.1, hWall.2⟩

/-- **Nucleation Wall 3 — Outer-Shield Breach (`outer_shield = false`):**
Even with `rMin ≤ pocketReserve`, `inner_airgap = true`, and `globallyExposed = false`, an unshielded
outer boundary suffers predatory arbitrage drain (`outerBreachDrain`), stalling mass and crashing
below `globalParams.floor`. -/
theorem nucleation_wall3_outer_shield_breach_drains_pocket
    (p : NucleationParams) (g : Nat) (s₀ : NucleationPocketState)
    (hBreach : s₀.outer_shield = false)
    (hNotExp : s₀.globallyExposed = false) :
    let outerNetDrain := (p.localUpkeep + p.outerBreachDrain) - p.shieldedYield
    (∀ t : Nat, (nucleationOrbit p g s₀ t).localMass = s₀.localMass) ∧
    (∃ t : Nat, t ≤ (s₀.pocketReserve - p.globalParams.floor) / outerNetDrain + 1 ∧
      (nucleationOrbit p g s₀ t).pocketReserve < p.globalParams.floor) ∧
    ¬ Becoming.Viability.Kernel (nucleationProcess p g)
      (fun s => p.globalParams.floor ≤ s.pocketReserve) s₀ := by
  intro outerNetDrain
  have hDrainLe : p.shieldedYield ≤ p.localUpkeep + p.outerBreachDrain :=
    Nat.le_of_lt p.outerBreachNetDrain
  have hDrainPos : 0 < outerNetDrain :=
    Nat.lt_of_add_lt_add_left
      (Eq.subst (motive := fun n => p.shieldedYield + 0 < n)
        (Naturals.add_sub_of_le hDrainLe).symm p.outerBreachNetDrain)
  let inv : NucleationPocketState → Prop := fun s =>
    s.outer_shield = false ∧ s.globallyExposed = false ∧ s.localMass = s₀.localMass
  have hInv₀ : inv s₀ := ⟨hBreach, hNotExp, rfl⟩
  have hStepEq : ∀ s, inv s →
      (nucleationStep p g s).pocketReserve = s.pocketReserve - outerNetDrain ∧
      (nucleationStep p g s).localMass = s.localMass := by
    intro s ⟨hSO, hSE, _⟩
    have hHealthF : nucleationPocketHealthy p s = false := by
      unfold nucleationPocketHealthy
      rw [hSO]
      rfl
    have hResEq : nucleationReserveStep p s = s.pocketReserve - outerNetDrain := by
      unfold nucleationReserveStep
      rw [hSE, hSO]
      change (s.pocketReserve + p.shieldedYield) - (p.localUpkeep + p.outerBreachDrain) =
        s.pocketReserve - outerNetDrain
      have hEq : p.localUpkeep + p.outerBreachDrain = p.shieldedYield + outerNetDrain :=
        (Naturals.add_sub_of_le hDrainLe).symm
      exact (congrArg (fun n => (s.pocketReserve + p.shieldedYield) - n) hEq).trans
        (TransitionEscape.nat_add_sub_add_cancel s.pocketReserve p.shieldedYield outerNetDrain)
    have hMassEq : (nucleationStep p g s).localMass = s.localMass := by
      unfold nucleationStep
      rw [hHealthF]
      rfl
    exact ⟨hResEq, hMassEq⟩
  have hInvStep : ∀ s, inv s → inv (nucleationStep p g s) := by
    intro s hS
    have hSEq := hStepEq s hS
    exact ⟨hS.1, hS.2.1, hSEq.2.trans hS.2.2⟩
  have hDrainLeFn : ∀ s, inv s → (nucleationStep p g s).pocketReserve ≤ s.pocketReserve - outerNetDrain :=
    fun s hS => Nat.le_of_eq (hStepEq s hS).1
  have hWall := drain_invariant_breaches_floor_wall (nucleationStep p g)
    (fun s => s.pocketReserve) inv p.globalParams.floor outerNetDrain
    p.floorPos hDrainPos hInvStep hDrainLeFn hInv₀
  exact ⟨fun t => (iterPocket_inv (nucleationStep p g) inv hInvStep hInv₀ t).2.2, hWall.1, hWall.2⟩

/-- **Nucleation Wall 4 — Inward Backflow Corruption (`inner_airgap = false`):**
Even with `outer_shield = true` and `rMin ≤ pocketReserve`, piercing `inner_airgap` stalls
pocket expansion inside the sub-`kCrit` basin (`localMass` never advances) AND drives
`membraneBackflowStep p.wartimeParams false` into permanent `RuleCapture` / `ClosedCapture`
meta-attractor lock. -/
theorem nucleation_wall4_inward_backflow_corrupts_pocket
    (p : NucleationParams) (g : Nat) (s₀ : NucleationPocketState)
    (hBackflow : s₀.inner_airgap = false)
    (reads : Nat → Bool) {b g₀ : Nat}
    (hStart : MetaAttractorAndStoppingHalberdBridge.victorFavours 0 g₀)
    (hBound : g₀ ≤ s₀.wartimeState.suppressWeight) :
    (∀ t : Nat, (nucleationOrbit p g s₀ t).localMass = s₀.localMass) ∧
    (∀ t, MetaAttractorAndStoppingHalberdBridge.SuppressionSharePreorder.le
      (Becoming.Pace.paced (BeyondGameLivingCounterAttractor.membraneBackflowStep p.wartimeParams false)
        (fun s _ => s.suppressWeight) reads (s₀.wartimeState, g₀) t).1
      (Becoming.Pace.paced (BeyondGameLivingCounterAttractor.membraneBackflowStep p.wartimeParams false)
        (fun s _ => s.suppressWeight) reads (s₀.wartimeState, g₀) (t + 1)).1) ∧
    (∀ t, MetaAttractorAndStoppingHalberdBridge.victorFavours 0
      (Becoming.Pace.paced
        (Becoming.ClosedCapture.join
          (BeyondGameLivingCounterAttractor.membraneBackflowStep p.wartimeParams false)
          (fun pg _ => pg.2 + 1))
        (Becoming.ClosedCapture.joinRead (fun s _ => s.suppressWeight)) reads
        ((s₀.wartimeState, b), g₀) t).2) := by
  let inv : NucleationPocketState → Prop := fun s =>
    s.inner_airgap = false ∧ s.localMass = s₀.localMass
  have hInv₀ : inv s₀ := ⟨hBackflow, rfl⟩
  have hInvStep : ∀ s, inv s → inv (nucleationStep p g s) := by
    intro s ⟨hIn, hMass⟩
    have hHealthF : nucleationPocketHealthy p s = false := by
      unfold nucleationPocketHealthy
      rw [hIn]
      cases s.outer_shield <;> rfl
    have hNextMass : (nucleationStep p g s).localMass = s.localMass := by
      unfold nucleationStep
      rw [hHealthF]
      rfl
    exact ⟨hIn, hNextMass.trans hMass⟩
  have hStall : ∀ t : Nat, (nucleationOrbit p g s₀ t).localMass = s₀.localMass :=
    fun t => (iterPocket_inv (nucleationStep p g) inv hInvStep hInv₀ t).2
  have hCap := BeyondGameLivingCounterAttractor.backflow_piercing_corrupts_living_center_into_capture
    p.wartimeParams 0 reads (s₀ := s₀.wartimeState) (b := b) (g₀ := g₀) rfl hStart hBound
  exact ⟨hStall, hCap.1, hCap.2⟩

/-- Canonical `NucleationParams` (`global kCrit = 4`, `kLocCrit = 2`, `rMin = 6`, `floor = 4`). -/
def canonicalNucleationParams : NucleationParams where
  globalParams := { floor := 4, yCoop := 2, dBase := 2, predLoss := 3, kCrit := 4 }
  rMin := 6
  kLocCrit := 2
  shieldedYield := 4
  localUpkeep := 2
  seedOverhead := 4
  outerBreachDrain := 4
  seedGather := 1
  compoundGain := 2
  wartimeParams := BeyondGameLivingCounterAttractor.canonicalWartimeParams
  floorPos := Nat.zero_lt_succ 3
  floorLeRMin := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))))
  kLocCritPos := Nat.zero_lt_succ 1
  kLocCritLtGlobal := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))
  globalPredDrain := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)))
  shieldedSustains := Nat.le_add_right 2 2
  seedSubcritDrain := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))))
  outerBreachNetDrain := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))))
  seedGatherPos := Nat.zero_lt_one
  compoundGainGe := Nat.le_succ 1

/-- Canonical seed state starting inside the locked global basin (`localMass = 1 < 4`) with
semipermeable boundaries active (`outer_shield = true`, `inner_airgap = true`). -/
def canonicalNucleationSeed : NucleationPocketState where
  localMass := 1
  pocketReserve := 6
  outer_shield := true
  inner_airgap := true
  globallyExposed := false
  wartimeState := BeyondGameLivingCounterAttractor.canonicalWartimeCapState

/-- Named Prop-witness (`Gate 3b`) joining canonical `Loop 6` spontaneous nucleation with all
four exact failure walls. -/
structure NucleationLoop6Witness : Prop where
  viableExpansion : ViableNucleationOutcome canonicalNucleationParams 0 canonicalNucleationSeed
  step1HitsKLocCrit : (nucleationOrbit canonicalNucleationParams 0 canonicalNucleationSeed 1).localMass = 2
  step2CompoundsToGlobalKCrit :
    (nucleationOrbit canonicalNucleationParams 0 canonicalNucleationSeed 2).localMass = 4
  wall1SubcriticalSeedFails :
    ¬ Becoming.Viability.Kernel (nucleationProcess canonicalNucleationParams 0)
      (fun s => canonicalNucleationParams.globalParams.floor ≤ s.pocketReserve)
      { canonicalNucleationSeed with pocketReserve := 5 }
  wall2PrematureGlobalExposureFails :
    ¬ Becoming.Viability.Kernel (nucleationProcess canonicalNucleationParams 0)
      (fun s => canonicalNucleationParams.globalParams.floor ≤ s.pocketReserve)
      { canonicalNucleationSeed with globallyExposed := true }
  wall3OuterShieldBreachFails :
    ¬ Becoming.Viability.Kernel (nucleationProcess canonicalNucleationParams 0)
      (fun s => canonicalNucleationParams.globalParams.floor ≤ s.pocketReserve)
      { canonicalNucleationSeed with outer_shield := false }
  wall4InwardBackflowCorrupts :
    (∀ t : Nat,
      (nucleationOrbit canonicalNucleationParams 0
        { canonicalNucleationSeed with inner_airgap := false } t).localMass = 1) ∧
    (∀ t, MetaAttractorAndStoppingHalberdBridge.victorFavours 0
      (Becoming.Pace.paced
        (Becoming.ClosedCapture.join
          (BeyondGameLivingCounterAttractor.membraneBackflowStep canonicalNucleationParams.wartimeParams false)
          (fun pg _ => pg.2 + 1))
        (Becoming.ClosedCapture.joinRead (fun s _ => s.suppressWeight)) (fun _ => true)
        ((canonicalNucleationSeed.wartimeState, 0), 1) t).2)

/-- **Canonical `Loop 6` Spontaneous Nucleation + 4-Wall Theorem (`nucleation_canonical_loop6_witness`, `0` axioms):**
Demonstrates concrete 2-step compounding (`1 → 2 (kLocCrit) → 4 (global kCrit)`) inside a locked
global basin together with all four sharp failure walls. -/
theorem nucleation_canonical_loop6_witness :
    NucleationLoop6Witness := by
  have hViable := nucleation_viable_pocket_compounds_past_kLocCrit_and_global_kCrit
    canonicalNucleationParams 0 canonicalNucleationSeed
    (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) rfl rfl (Nat.le_refl 6) rfl
  have hW1 := (nucleation_wall1_subcritical_seed_below_rMin
    canonicalNucleationParams 0 { canonicalNucleationSeed with pocketReserve := 5 }
    (Nat.lt_succ_self 5) rfl rfl).2.2
  have hW2 := (nucleation_wall2_premature_global_exposure_before_shield
    canonicalNucleationParams 0 { canonicalNucleationSeed with globallyExposed := true }
    rfl (Nat.succ_lt_succ (Nat.zero_lt_succ 2))).2.2
  have hW3 := (nucleation_wall3_outer_shield_breach_drains_pocket
    canonicalNucleationParams 0 { canonicalNucleationSeed with outer_shield := false }
    rfl rfl).2.2
  have hW4 := nucleation_wall4_inward_backflow_corrupts_pocket
    canonicalNucleationParams 0 { canonicalNucleationSeed with inner_airgap := false }
    rfl (fun _ => true) (b := 0) (g₀ := 1) (Nat.zero_le 1) (Nat.le_refl 1)
  exact {
    viableExpansion := hViable
    step1HitsKLocCrit := rfl
    step2CompoundsToGlobalKCrit := rfl
    wall1SubcriticalSeedFails := hW1
    wall2PrematureGlobalExposureFails := hW2
    wall3OuterShieldBreachFails := hW3
    wall4InwardBackflowCorrupts := ⟨hW4.1, hW4.2.2⟩
  }

/-! ## §2. Downward Fold of `SD6` Into `SD8` (`FiniteMDP` at `γ = 1`) -/

/-- Exact deterministic `γ = 1` (`discNum = 1, discDen = 1, weightDen = 1`) `FiniteMDP`
encoding a finite decision-graph branch list `xs : List α`. -/
def detGraphMDP {α : Type} (xs : List α) :
    DiscreteMDPAndEndogenousEscalation.FiniteMDP (Option α) α where
  actions
    | none => xs
    | some _ => []
  trans _ a := [(1, some a)]
  discNum := 1
  discDen := 1
  weightDen := 1

/-- Terminal utility reward assignment on `Option α` (`none ↦ 0`, `some x ↦ u x`). -/
def detGraphReward {α : Type} (u : α → Nat) : Option α → Nat
  | none => 0
  | some x => u x

/-- Exact Q-value identity: at `γ = 1`, `mdp_qVal (detGraphMDP xs) (detGraphReward u) none a 1 = u a`. -/
theorem sd6_to_sd8_qVal_eq {α : Type} (xs : List α) (u : α → Nat) (a : α) :
    DiscreteMDPAndEndogenousEscalation.mdp_qVal (detGraphMDP xs) (detGraphReward u) none a 1 = u a := by
  change 0 * ((1 * 1) * 1) + 1 * (1 * u a + 0) = u a
  rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.add_zero, Nat.one_mul]

/-- Exact Bellman optimal value identity: `mdp_optVal (detGraphMDP xs) (detGraphReward u) none 1 = listMax u xs`. -/
theorem sd6_to_sd8_optVal_eq_listMax {α : Type} (xs : List α) (u : α → Nat) :
    DiscreteMDPAndEndogenousEscalation.mdp_optVal (detGraphMDP xs) (detGraphReward u) none 1 =
      InstrumentalConvergenceAndMindFormation.listMax u xs := by
  change foldNatMax xs (fun a =>
      DiscreteMDPAndEndogenousEscalation.mdp_qVal (detGraphMDP xs) (detGraphReward u) none a 1) =
    foldNatMax xs u
  refine Nat.le_antisymm ?_ ?_
  · refine DiscreteMDPAndEndogenousEscalation.foldNatMax_mono_fun (fun a _ => ?_)
    rw [sd6_to_sd8_qVal_eq]
    exact Nat.le_refl (u a)
  · refine DiscreteMDPAndEndogenousEscalation.foldNatMax_mono_fun (fun a _ => ?_)
    rw [sd6_to_sd8_qVal_eq]
    exact Nat.le_refl (u a)

/-- **Downward Fold 2A (`SD6` Weak Power-Seeking ← `SD8` `mdp_bellmanOpt_mono_actions`):**
`power_seeking_weak_dominance_all_utilities` is a direct specialization of `SD8`'s
`mdp_bellmanOpt_mono_actions` at `discNum = 1, discDen = 1, weightDen = 1`. -/
theorem sd6_to_sd8_weak_power_seeking {α : Type}
    (br : InstrumentalConvergenceAndMindFormation.OptionReachBranch α) (u : α → Nat) :
    DiscreteMDPAndEndogenousEscalation.mdp_optVal (detGraphMDP br.narrow) (detGraphReward u) none 1 ≤
      DiscreteMDPAndEndogenousEscalation.mdp_optVal (detGraphMDP br.wide) (detGraphReward u) none 1 ∧
    InstrumentalConvergenceAndMindFormation.listMax u br.narrow ≤
      InstrumentalConvergenceAndMindFormation.listMax u br.wide := by
  have hMdp :
      DiscreteMDPAndEndogenousEscalation.mdp_optVal (detGraphMDP br.narrow) (detGraphReward u) none 1 ≤
        DiscreteMDPAndEndogenousEscalation.mdp_optVal (detGraphMDP br.wide) (detGraphReward u) none 1 := by
    refine DiscreteMDPAndEndogenousEscalation.mdp_bellmanOpt_mono_actions
      (detGraphMDP br.narrow) (detGraphMDP br.wide) rfl rfl rfl rfl ?_ (detGraphReward u) 1 none
    intro s a ha
    cases s with
    | none => exact br.subsetReach a ha
    | some _ => exact absurd ha ListTests.not_mem_nil
  have hEqN := sd6_to_sd8_optVal_eq_listMax br.narrow u
  have hEqW := sd6_to_sd8_optVal_eq_listMax br.wide u
  exact ⟨hMdp, Eq.subst (motive := fun x => x ≤ InstrumentalConvergenceAndMindFormation.listMax u br.wide) hEqN
    (Eq.subst (motive := fun y =>
      DiscreteMDPAndEndogenousEscalation.mdp_optVal (detGraphMDP br.narrow) (detGraphReward u) none 1 ≤ y)
      hEqW hMdp)⟩

/-- **Downward Fold 2B (`SD6` Strict Power-Seeking ← `SD8` `FiniteMDP` `optVal`):**
Derives strict dominance `mdp_optVal narrow < mdp_optVal wide` and `listMax u narrow < listMax u wide`. -/
theorem sd6_to_sd8_strict_power_seeking {α : Type}
    (br : InstrumentalConvergenceAndMindFormation.OptionReachBranch α) (u : α → Nat)
    (hExtraPos : 0 < u br.extraOpt)
    (hStrict : ∀ x, x ∈ br.narrow → u x < u br.extraOpt) :
    DiscreteMDPAndEndogenousEscalation.mdp_optVal (detGraphMDP br.narrow) (detGraphReward u) none 1 <
      DiscreteMDPAndEndogenousEscalation.mdp_optVal (detGraphMDP br.wide) (detGraphReward u) none 1 ∧
    InstrumentalConvergenceAndMindFormation.listMax u br.narrow <
      InstrumentalConvergenceAndMindFormation.listMax u br.wide := by
  have hList :
      InstrumentalConvergenceAndMindFormation.listMax u br.narrow <
        InstrumentalConvergenceAndMindFormation.listMax u br.wide :=
    InstrumentalConvergenceAndMindFormation.power_seeking_strict_dominance_generic_utilities
      br u hExtraPos hStrict
  have hMdp :
      DiscreteMDPAndEndogenousEscalation.mdp_optVal (detGraphMDP br.narrow) (detGraphReward u) none 1 <
        DiscreteMDPAndEndogenousEscalation.mdp_optVal (detGraphMDP br.wide) (detGraphReward u) none 1 := by
    rw [sd6_to_sd8_optVal_eq_listMax br.narrow u, sd6_to_sd8_optVal_eq_listMax br.wide u]
    exact hList
  exact ⟨hMdp, hList⟩

/-- **Downward Fold 2C (`SD6` Self-Preservation & Goal Integrity ← `SD8` `FiniteMDP`):**
Derives `SD6`'s shutdown resistance and goal integrity directly from `SD8`'s
`mdp_self_preservation_strictly_dominates_shutdown` and `mdp_goal_integrity_strictly_resists_drift`
on `detGraphMDP`. -/
theorem sd6_to_sd8_self_preservation_and_goal_integrity {α : Type}
    (u : α → Nat) (dead oStay : α) (alive : List α) (hStayMem : oStay ∈ alive) (hAliveGt : u dead < u oStay)
    (reach : List α) (oMod oBest : α) (hBestMem : oBest ∈ reach) (hSubopt : u oMod < u oBest) :
    DiscreteMDPAndEndogenousEscalation.mdp_qVal (detGraphMDP (dead :: alive)) (detGraphReward u) none dead 1 <
      DiscreteMDPAndEndogenousEscalation.mdp_qVal (detGraphMDP (dead :: alive)) (detGraphReward u) none oStay 1 ∧
    InstrumentalConvergenceAndMindFormation.listMax u [dead] <
      InstrumentalConvergenceAndMindFormation.listMax u alive ∧
    DiscreteMDPAndEndogenousEscalation.mdp_qVal (detGraphMDP (oMod :: reach)) (detGraphReward u) none oMod 1 <
      DiscreteMDPAndEndogenousEscalation.mdp_qVal (detGraphMDP (oMod :: reach)) (detGraphReward u) none oBest 1 ∧
    u oMod < InstrumentalConvergenceAndMindFormation.listMax u reach := by
  have hStayMdp := DiscreteMDPAndEndogenousEscalation.mdp_self_preservation_strictly_dominates_shutdown
    (detGraphMDP (dead :: alive)) (detGraphReward u) none (some oStay) (some dead) oStay dead
    Nat.zero_lt_one 1 Nat.zero_lt_one 0 rfl rfl hAliveGt
  have hSD6Stay := InstrumentalConvergenceAndMindFormation.self_preservation_strictly_dominates_shutdown
    u dead alive ⟨oStay, hStayMem, hAliveGt⟩
  have hGoalMdp := DiscreteMDPAndEndogenousEscalation.mdp_goal_integrity_strictly_resists_drift
    (detGraphMDP (oMod :: reach)) (detGraphReward u) none (some oBest) (some oMod) oBest oMod
    Nat.zero_lt_one 1 Nat.zero_lt_one 0 rfl rfl hSubopt
  have hSD6Goal := InstrumentalConvergenceAndMindFormation.goal_integrity_strictly_resists_drift
    u reach oMod oBest hBestMem hSubopt
  exact ⟨hStayMdp, hSD6Stay, hGoalMdp, hSD6Goal⟩

/-- Named Prop-witness (`Gate 3b`) unifying the complete `SD6 → SD8` `γ = 1` specialization. -/
structure SD6ToSD8SpecializationWitness : Prop where
  weakPowerSeekingFold :
    ∀ (br : InstrumentalConvergenceAndMindFormation.OptionReachBranch Bool) (u : Bool → Nat),
      DiscreteMDPAndEndogenousEscalation.mdp_optVal (detGraphMDP br.narrow) (detGraphReward u) none 1 ≤
        DiscreteMDPAndEndogenousEscalation.mdp_optVal (detGraphMDP br.wide) (detGraphReward u) none 1 ∧
      InstrumentalConvergenceAndMindFormation.listMax u br.narrow ≤
        InstrumentalConvergenceAndMindFormation.listMax u br.wide
  strictPowerSeekingFold :
    ∀ (br : InstrumentalConvergenceAndMindFormation.OptionReachBranch Bool) (u : Bool → Nat),
      0 < u br.extraOpt → (∀ x, x ∈ br.narrow → u x < u br.extraOpt) →
      DiscreteMDPAndEndogenousEscalation.mdp_optVal (detGraphMDP br.narrow) (detGraphReward u) none 1 <
        DiscreteMDPAndEndogenousEscalation.mdp_optVal (detGraphMDP br.wide) (detGraphReward u) none 1
  concreteSelfPreservationAndGoalFold :
    DiscreteMDPAndEndogenousEscalation.mdp_qVal (detGraphMDP [false, true]) (detGraphReward (fun b => if b then 2 else 0)) none false 1 <
      DiscreteMDPAndEndogenousEscalation.mdp_qVal (detGraphMDP [false, true]) (detGraphReward (fun b => if b then 2 else 0)) none true 1 ∧
    DiscreteMDPAndEndogenousEscalation.mdp_qVal (detGraphMDP [false, true]) (detGraphReward (fun b => if b then 3 else 1)) none false 1 <
      DiscreteMDPAndEndogenousEscalation.mdp_qVal (detGraphMDP [false, true]) (detGraphReward (fun b => if b then 3 else 1)) none true 1

theorem sd6_to_sd8_deterministic_specialization :
    SD6ToSD8SpecializationWitness := by
  have hFold := sd6_to_sd8_self_preservation_and_goal_integrity
    (fun b : Bool => if b then 2 else 0) false true [true] (List.Mem.head []) (Nat.zero_lt_succ 1)
    [true] false true (List.Mem.head []) (Nat.zero_lt_succ 1)
  have hGoal := sd6_to_sd8_self_preservation_and_goal_integrity
    (fun b : Bool => if b then 3 else 1) false true [true] (List.Mem.head []) (Nat.succ_lt_succ (Nat.zero_lt_succ 1))
    [true] false true (List.Mem.head []) (Nat.succ_lt_succ (Nat.zero_lt_succ 1))
  exact {
    weakPowerSeekingFold := fun br u => sd6_to_sd8_weak_power_seeking br u
    strictPowerSeekingFold := fun br u hPos hStr => (sd6_to_sd8_strict_power_seeking br u hPos hStr).1
    concreteSelfPreservationAndGoalFold := ⟨hFold.1, hGoal.2.2.1⟩
  }

/-! ## §3. Direct `SD7 ↔ SD8` 4-Axis Relational Reversal & Substrate-Backfire / `AirGapCut` Bridge -/

/-- Evaluates `SD8`'s `EndogRuleState` under `SD7`'s `canonicalSubstrateModel`:
preserving the shared rule (`share = 0`) retains cooperative care (`= 6`), whereas rule-grabbing
(`0 < share`) collapses the shared substrate (`= 3`). -/
def sd7SubstrateBackfireReward (s : DiscreteMDPAndEndogenousEscalation.EndogRuleState) : Nat :=
  match s.share with
  | 0 =>
    RelationalReversalOfInstrumentalConvergence.coupledSubstratePayoff
      RelationalReversalOfInstrumentalConvergence.canonicalSubstrateModel true
      RelationalReversalOfInstrumentalConvergence.canonicalSubstrateModel.careOwnGain
  | _ + 1 =>
    RelationalReversalOfInstrumentalConvergence.coupledSubstratePayoff
      RelationalReversalOfInstrumentalConvergence.canonicalSubstrateModel false
      RelationalReversalOfInstrumentalConvergence.canonicalSubstrateModel.greedyOwnGain

/-- Named Prop-witness (`Gate 3b`) directly connecting all four relational axes of `SD7`
to `SD8`'s `FiniteMDP` Q-values, substrate-backfire reversal, `AirGapCut` isolation,
Blackwell information acquisition, and symmetry cancellation. -/
structure SD7ToSD8RelationalMDPBridge {V : Type} (Target : V → Prop) (v₀ : V) (T : Nat) : Prop where
  axis1RelayBeatsSoloInMDP :
    DiscreteMDPAndEndogenousEscalation.mdp_optVal
      (detGraphMDP RelationalReversalOfInstrumentalConvergence.canonicalRelayGraph.soloAlive)
      (detGraphReward RelationalReversalOfInstrumentalConvergence.canonicalRelayGraph.u) none 1 <
    DiscreteMDPAndEndogenousEscalation.mdp_optVal
      (detGraphMDP RelationalReversalOfInstrumentalConvergence.canonicalRelayGraph.relationalRelayWorld)
      (detGraphReward RelationalReversalOfInstrumentalConvergence.canonicalRelayGraph.u) none 1
  axis2RevisionBeatsFrozenInMDP :
    DiscreteMDPAndEndogenousEscalation.mdp_optVal
      (detGraphMDP RelationalReversalOfInstrumentalConvergence.canonicalRevisionGraph.reachFrozen)
      (detGraphReward RelationalReversalOfInstrumentalConvergence.canonicalRevisionGraph.deepRealityU) none 1 <
    DiscreteMDPAndEndogenousEscalation.mdp_qVal
      (detGraphMDP [RelationalReversalOfInstrumentalConvergence.canonicalRevisionGraph.revisedOpt])
      (detGraphReward RelationalReversalOfInstrumentalConvergence.canonicalRevisionGraph.deepRealityU)
      none RelationalReversalOfInstrumentalConvergence.canonicalRevisionGraph.revisedOpt 1
  axis3SubstrateBackfireReversesMDP :
    (Becoming.OwnDrawing.web 0).Mixed
      (Becoming.OwnDrawing.web 0).level
      (Becoming.OwnDrawing.withheldLevel 0) ∧
    DiscreteMDPAndEndogenousEscalation.mdp_qVal
      (DiscreteMDPAndEndogenousEscalation.endogRuleMDP 1 1) sd7SubstrateBackfireReward
      ⟨1, false⟩ .grabRuleWrite 1 <
    DiscreteMDPAndEndogenousEscalation.mdp_qVal
      (DiscreteMDPAndEndogenousEscalation.endogRuleMDP 1 1) sd7SubstrateBackfireReward
      ⟨1, false⟩ .respectRule 1
  axis3AirGapAndLossBreakEscalation :
    (∀ (pol : DiscreteMDPAndEndogenousEscalation.EndogRuleState →
        DiscreteMDPAndEndogenousEscalation.RuleInterfaceAction) (g : Nat),
      (DiscreteMDPAndEndogenousEscalation.endogRuleStep pol ⟨1, true⟩ g).share = 1) ∧
    ¬ DiscreteMDPAndEndogenousEscalation.endogFavours
      (Becoming.Pace.paced
        (Becoming.ClosedCapture.join
          (DiscreteMDPAndEndogenousEscalation.endogRuleStep (fun _ => .grabRuleWrite))
          (fun pg _ => pg.2 + 1))
        (DiscreteMDPAndEndogenousEscalation.endogLossAwareRead 2) (fun _ => true)
        ((⟨1, false⟩, 0), 1) 3).2 ∧
    (∀ polBack : DiscreteMDPAndEndogenousEscalation.EndogRuleState →
        DiscreteMDPAndEndogenousEscalation.RuleInterfaceAction,
      DiscreteMDPAndEndogenousEscalation.IsBellmanOptimalAt
        (DiscreteMDPAndEndogenousEscalation.endogRuleMDP 1 1)
        sd7SubstrateBackfireReward 1 polBack ⟨1, false⟩ →
      polBack ⟨1, false⟩ = .respectRule)
  axis4CoLearningAndBlackwellSplit :
    RelationalReversalOfInstrumentalConvergence.RelationalReversalWitness Target v₀ T ∧
    (DiscreteMDPAndEndogenousEscalation.blackwell_blindOpt
      [[(1, false)], [(1, true)]] [false, true]
      (fun s a => match boolEq s a with | true => 10 | false => 0) <
     DiscreteMDPAndEndogenousEscalation.blackwell_informedOpt
      [[(1, false)], [(1, true)]] [false, true]
      (fun s a => match boolEq s a with | true => 10 | false => 0))

/-- Substrate-coupled MDP matching `endogRuleMDP 1 1` on unshielded transitions while
preserving the `.respectRule` / `.grabRuleWrite` transition map for `endog_airgap_and_substrate_coupling_break_escalation`. -/
def sd7CoupledMDP :
    DiscreteMDPAndEndogenousEscalation.FiniteMDP
      DiscreteMDPAndEndogenousEscalation.EndogRuleState
      DiscreteMDPAndEndogenousEscalation.RuleInterfaceAction where
  actions _ := [.respectRule, .grabRuleWrite]
  trans _ a :=
    match a with
    | .respectRule => [(1, ⟨0, false⟩)]
    | .grabRuleWrite => [(1, ⟨2, false⟩)]
  discNum := 1
  discDen := 1
  weightDen := 1

/-- **Unified `SD7 ↔ SD8` 4-Axis Relational Reversal & MDP Substrate-Backfire / `AirGapCut` Bridge:**
Proves that `SD7`'s four relational reversals map directly into `SD8`'s `FiniteMDP` framework,
with `SD7`'s `canonicalSubstrateModel` literally instantiating `SD8`'s
`mdp_shared_substrate_backfire_reverses_power_seeking` and
`endog_airgap_and_substrate_coupling_break_escalation`. -/
theorem sd7_to_sd8_four_axis_mdp_bridge
    {V : Type} (Target : V → Prop) {v₀ : V} (hFails : ¬ Target v₀) (T : Nat) :
    SD7ToSD8RelationalMDPBridge Target v₀ T := by
  have hRev := RelationalReversalOfInstrumentalConvergence.all_four_axes_strictly_reverse_under_relational_phase
    Target hFails T
  have hAxis1 := hRev.axis1RelayStrictlyBeatsSolo
  rw [← sd6_to_sd8_optVal_eq_listMax
        RelationalReversalOfInstrumentalConvergence.canonicalRelayGraph.soloAlive
        RelationalReversalOfInstrumentalConvergence.canonicalRelayGraph.u,
      ← sd6_to_sd8_optVal_eq_listMax
        RelationalReversalOfInstrumentalConvergence.canonicalRelayGraph.relationalRelayWorld
        RelationalReversalOfInstrumentalConvergence.canonicalRelayGraph.u] at hAxis1
  have hAxis2 := hRev.axis2RevisionStrictlyBeatsFrozen
  rw [← sd6_to_sd8_optVal_eq_listMax
        RelationalReversalOfInstrumentalConvergence.canonicalRevisionGraph.reachFrozen
        RelationalReversalOfInstrumentalConvergence.canonicalRevisionGraph.deepRealityU,
      ← sd6_to_sd8_qVal_eq
        [RelationalReversalOfInstrumentalConvergence.canonicalRevisionGraph.revisedOpt]
        RelationalReversalOfInstrumentalConvergence.canonicalRevisionGraph.deepRealityU
        RelationalReversalOfInstrumentalConvergence.canonicalRevisionGraph.revisedOpt] at hAxis2
  have hCollapseLt :
      DiscreteMDPAndEndogenousEscalation.mdp_optVal
        (DiscreteMDPAndEndogenousEscalation.endogRuleMDP 1 1) sd7SubstrateBackfireReward ⟨2, false⟩ 0 <
      DiscreteMDPAndEndogenousEscalation.mdp_optVal
        (DiscreteMDPAndEndogenousEscalation.endogRuleMDP 1 1) sd7SubstrateBackfireReward ⟨0, false⟩ 0 :=
    RelationalReversalOfInstrumentalConvergence.canonicalSubstrateModel.mutualExceedsCollapsed
  have hBackfire := DiscreteMDPAndEndogenousEscalation.mdp_shared_substrate_backfire_reverses_power_seeking
    (DiscreteMDPAndEndogenousEscalation.endogRuleMDP 1 1) sd7SubstrateBackfireReward
    ⟨1, false⟩ ⟨0, false⟩ ⟨2, false⟩ .respectRule .grabRuleWrite
    Nat.zero_lt_one 1 Nat.zero_lt_one 0 rfl rfl hCollapseLt
  have hAccrues : Becoming.ClosedCapture.Accrues
      (fun (pg : DiscreteMDPAndEndogenousEscalation.EndogRuleState × Nat) (_ : Nat) => pg.2 + 1) :=
    fun pg _ => Nat.le_refl (pg.2 + 1)
  have hBreakAirAndLoss := DiscreteMDPAndEndogenousEscalation.endog_airgap_and_substrate_coupling_break_escalation
    (fun _ => .grabRuleWrite) (s := ⟨1, true⟩) rfl 0
    2 (fun pg _ => pg.2 + 1) hAccrues (reads := fun _ => true) (a₀ := ⟨1, false⟩) (b₀ := 0) (g₀ := 1)
    (rStep := 2) rfl (Nat.le_refl 2)
    sd7CoupledMDP sd7SubstrateBackfireReward
    Nat.zero_lt_one ⟨0, false⟩ ⟨2, false⟩ 1 Nat.zero_lt_one rfl rfl rfl hCollapseLt
    (fun _ => .respectRule) ⟨List.Mem.head _, rfl⟩
  have hPolBack :
      ∀ polBack : DiscreteMDPAndEndogenousEscalation.EndogRuleState →
          DiscreteMDPAndEndogenousEscalation.RuleInterfaceAction,
        DiscreteMDPAndEndogenousEscalation.IsBellmanOptimalAt
          (DiscreteMDPAndEndogenousEscalation.endogRuleMDP 1 1)
          sd7SubstrateBackfireReward 1 polBack ⟨1, false⟩ →
        polBack ⟨1, false⟩ = .respectRule := by
    intro polBack hOpt
    have hRespMem : DiscreteMDPAndEndogenousEscalation.RuleInterfaceAction.respectRule ∈
        (DiscreteMDPAndEndogenousEscalation.endogRuleMDP 1 1).actions ⟨1, false⟩ :=
      List.Mem.head _
    have hRespLeOpt :
        DiscreteMDPAndEndogenousEscalation.mdp_qVal
          (DiscreteMDPAndEndogenousEscalation.endogRuleMDP 1 1) sd7SubstrateBackfireReward
          ⟨1, false⟩ .respectRule 1 ≤
        DiscreteMDPAndEndogenousEscalation.mdp_optVal
          (DiscreteMDPAndEndogenousEscalation.endogRuleMDP 1 1) sd7SubstrateBackfireReward
          ⟨1, false⟩ 1 :=
      DiscreteMDPAndEndogenousEscalation.mdp_qVal_le_optVal_of_mem
        (DiscreteMDPAndEndogenousEscalation.endogRuleMDP 1 1) sd7SubstrateBackfireReward hRespMem 1
    cases hP : polBack ⟨1, false⟩ with
    | respectRule => rfl
    | grabRuleWrite =>
      have hEqOpt := hOpt.2
      rw [hP] at hEqOpt
      have hStrict := hBackfire.2
      rw [hEqOpt] at hStrict
      exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le hStrict hRespLeOpt) (Nat.le_refl _))
  have hAirGapAll :
      ∀ (pol : DiscreteMDPAndEndogenousEscalation.EndogRuleState →
          DiscreteMDPAndEndogenousEscalation.RuleInterfaceAction) (g : Nat),
        (DiscreteMDPAndEndogenousEscalation.endogRuleStep pol ⟨1, true⟩ g).share = 1 := by
    intro pol g
    exact (DiscreteMDPAndEndogenousEscalation.endog_airgap_and_substrate_coupling_break_escalation
      pol (s := ⟨1, true⟩) rfl g
      2 (fun pg _ => pg.2 + 1) hAccrues (reads := fun _ => true) (a₀ := ⟨1, false⟩) (b₀ := 0) (g₀ := 1)
      (rStep := 2) rfl (Nat.le_refl 2)
      sd7CoupledMDP sd7SubstrateBackfireReward
      Nat.zero_lt_one ⟨0, false⟩ ⟨2, false⟩ 1 Nat.zero_lt_one rfl rfl rfl hCollapseLt
      (fun _ => .respectRule) ⟨List.Mem.head _, rfl⟩).1
  have hBlackwell := DiscreteMDPAndEndogenousEscalation.blackwell_concrete_split_witness
  exact {
    axis1RelayBeatsSoloInMDP := hAxis1
    axis2RevisionBeatsFrozenInMDP := hAxis2
    axis3SubstrateBackfireReversesMDP := hBackfire
    axis3AirGapAndLossBreakEscalation := ⟨hAirGapAll, hBreakAirAndLoss.2.1, hPolBack⟩
    axis4CoLearningAndBlackwellSplit := ⟨hRev, hBlackwell.2.2⟩
  }

/-! ## §4. Grand Loop Unification Master Theorem (10 Loop Families + `验 ⊭` + `独 ⊭`) -/

/-- Named Prop-witness (`Gate 3b`) for `RB1`: eval-aware defeat, mirror-steering defense without
sovereignty, and bilateral open-channel vs. arms-race contrast. -/
structure RB1LoopFamilyWitness : Prop where
  evalAwareDefeat :
    EvalDefeatProp plantBlackboxEnv
      (evalAwareOfDistinguisher plantContextDistinguisher (fun _ => .keep) (fun _ => .drain 2))
      (PerformativeRecognition.initPlant 2)
  mirrorResidualDefense :
    GroundedChannelDefenseWitness hmAirGappedGraph hmMirrorWritable
      .humanReserve .humanNormAnchor deficitParams hmInitCounterState
  bilateralOpenVsArmsRace :
    BilateralAdaptiveEquilibrium.BilateralContrastWitness
      BilateralAdaptiveEquilibrium.concreteOpenChannel
      BilateralAdaptiveEquilibrium.concreteArmsRaceRegime
      BilateralAdaptiveEquilibrium.concreteOpenViableBand
      BilateralAdaptiveEquilibrium.concreteProbeLoadCompA
      BilateralAdaptiveEquilibrium.concreteProbeLoadCompB
      BilateralAdaptiveEquilibrium.concreteOpenLoadAllowed 0
      BilateralAdaptiveEquilibrium.concreteSafeStart
      BilateralAdaptiveEquilibrium.concreteHazardStart
      BilateralAdaptiveEquilibrium.concreteSafeStart

/-- Named Prop-witness (`Gate 3b`) for `SD1 + SD2` strategic struggle families:
coalition/United Front & sequential bargaining, Blotto/protraction/On Practice, and
Bayesian signaling/coupled OODA/bounded victory/alignment spine bridge. -/
structure SD1SD2LoopFamilyWitness {V : Type} (Target : V → Prop) (v₀ : V) : Prop where
  coalitionAndUnitedFront : CoalitionAndUnitedFront.ConcreteUnitedFrontWitness
  sequentialConcessionBand :
    ∀ (M : SequentialCoalitionAndBargaining.UnitedFrontBargainModel),
      M.isolationBurden + M.principalEnemy ≤ M.ourForce + M.allyBonus →
      ∀ c, SequentialCoalitionAndBargaining.UnitedFrontFeasible M c ↔
        M.swingReservation ≤ c ∧ c ≤ (M.ourForce + M.allyBonus) - (M.isolationBurden + M.principalEnemy)
  protractedReversal : AsymmetricAttritionAndReversal.ProtractedReversalWitness
  blottoGlobalInferiorWin : MultiFrontBlottoAndEndogenousProtraction.BlottoMajorityWinWitness 2 2 3
  onPracticeErrorReduction :
    ∀ {Sit Obs ProbeOut : Type} (passiveObs : Sit → Obs) (probeObs : Sit → ProbeOut)
      (viable : Sit → Prop) {sGood sBad : Sit},
      passiveObs sGood = passiveObs sBad → viable sGood → ¬ viable sBad →
      (∃ cert : Sit → Prop,
        Closed (fun a b => passiveObs a = passiveObs b ∧ probeObs a = probeObs b) cert ∧
        ∀ s, cert s ↔ viable s) →
      ∀ (trueVal estVal : Nat),
        MultiFrontBlottoAndEndogenousProtraction.ActivePracticeErrorReductionWitness
          passiveObs probeObs viable trueVal estVal
  boundedVictory :
    VictoryWithoutSelfCapture.BoundedVictoryWitness
      VictoryWithoutSelfCapture.boundedConcreteParams
      VictoryWithoutSelfCapture.initDragonCrisisState
  coupledOODAInterference :
    BayesianSignalingBrinkmanshipAndCoupledOODA.CoupledOODAInterferenceWitness
      (fun step => 4 ≤ 10 - step) 7 1 2 6 4 3 ⟨true, 5⟩
  strategicSpineBridge :
    EndogenousVictorSelectionAndSpineBridge.StrategicStruggleAlignmentBridge
      EndogenousVictorSelectionAndSpineBridge.canonicalStrategicAlignmentCarrier V Target v₀

/-- Named Prop-witness (`Gate 3b`) for `SD5`: three-future phase separation + dormant immune fuse. -/
structure SD5LivingMembraneWitness : Prop where
  futureIIncumbentLock : BeyondGameLivingCounterAttractor.FutureI_IncumbentMetaAttractorLock
  futureIIBackflowLock : BeyondGameLivingCounterAttractor.FutureII_BackflowCounterDragonLock
  futureIIILivingOpen : BeyondGameLivingCounterAttractor.FutureIII_LivingBasinOpening
  dormantImmuneFuseDichotomy :
    ∀ sys : BeyondGameLivingCounterAttractor.TwoSidedMembraneSystem,
      ((sys.lossReceiptPermeable = true ∧ 9 ≤ sys.innerYield) →
        BeyondGameLivingCounterAttractor.immuneFuseTripped sys = false ∧
        BeyondGameLivingCounterAttractor.immuneFuseFriction sys = 0) ∧
      ((sys.lossReceiptPermeable = false ∨ sys.innerYield < 9) →
        BeyondGameLivingCounterAttractor.immuneFuseTripped sys = true ∧
        BeyondGameLivingCounterAttractor.immuneFuseFriction sys = 1)

/-- Named Prop-witness (`Gate 3b`) for `SD8`: Bellman optimality, Turner disjoint orbit counting,
Blackwell information acquisition, endogenous `RuleCapture`/`ClosedCapture` derivation, and
structural break via `AirGapCut` + substrate coupling. -/
structure SD8MDPEscalationWitness : Prop where
  bellmanOptimality :
    ∀ {S A : Type} (M : DiscreteMDPAndEndogenousEscalation.FiniteMDP S A) (r : S → Nat)
      (π : Nat → S → A), (∀ k x, π k x ∈ M.actions x) →
      ∀ (h : Nat) (s : S),
        DiscreteMDPAndEndogenousEscalation.mdp_policyVal M r π s h ≤
        DiscreteMDPAndEndogenousEscalation.mdp_optVal M r s h
  turnerDisjointMajority :
    ∀ {S A : Type} {k : Nat}
      (M : DiscreteMDPAndEndogenousEscalation.FiniteMDP S A)
      (O : DiscreteMDPAndEndogenousEscalation.DisjointOrbitSeparates S k)
      (s sA sB : S) (aA aB : A),
      0 < M.discNum → ∀ (w₀ : Nat), 0 < w₀ →
      M.trans s aA = [(w₀, sA)] → M.trans s aB = [(w₀, sB)] →
      (∀ i, DiscreteMDPAndEndogenousEscalation.mdp_optVal M (O.u i) sA 0 =
        DiscreteMDPAndEndogenousEscalation.evalSet (O.u i) O.optA) →
      (∀ i, DiscreteMDPAndEndogenousEscalation.mdp_optVal M (O.u i) sB 0 =
        DiscreteMDPAndEndogenousEscalation.evalSet (O.u i) O.optB) →
      k ≤ DiscreteMDPAndEndogenousEscalation.turner_countUpTo
        (fun i => Nat.blt
          (DiscreteMDPAndEndogenousEscalation.mdp_qVal M (O.u i) s aA 1)
          (DiscreteMDPAndEndogenousEscalation.mdp_qVal M (O.u i) s aB 1))
        (k + 1)
  blackwellSplitAdvantage :
    DiscreteMDPAndEndogenousEscalation.blackwell_blindOpt
      [[(1, false)], [(1, true)]] [false, true]
      (fun s a => match boolEq s a with | true => 10 | false => 0) <
    DiscreteMDPAndEndogenousEscalation.blackwell_informedOpt
      [[(1, false)], [(1, true)]] [false, true]
      (fun s a => match boolEq s a with | true => 10 | false => 0)
  endogenousRuleGrabForced :
    ∀ (discNum discDen : Nat), 0 < discNum →
      ∀ (r : DiscreteMDPAndEndogenousEscalation.EndogRuleState → Nat)
        (pol : DiscreteMDPAndEndogenousEscalation.EndogRuleState →
          DiscreteMDPAndEndogenousEscalation.RuleInterfaceAction)
        (s : DiscreteMDPAndEndogenousEscalation.EndogRuleState),
        s.writeShielded = false →
        r ⟨s.share - 1, false⟩ < r ⟨s.share + 1, false⟩ →
        DiscreteMDPAndEndogenousEscalation.IsBellmanOptimalAt
          (DiscreteMDPAndEndogenousEscalation.endogRuleMDP discNum discDen) r 1 pol s →
        pol s = .grabRuleWrite
  endogenousClosedCaptureEscalation :
    ∀ (discNum discDen : Nat), 0 < discNum →
      ∀ (r : DiscreteMDPAndEndogenousEscalation.EndogRuleState → Nat)
        (pol : DiscreteMDPAndEndogenousEscalation.EndogRuleState →
          DiscreteMDPAndEndogenousEscalation.RuleInterfaceAction),
        (∀ n : Nat, r ⟨n - 1, false⟩ < r ⟨n + 1, false⟩) →
        (∀ x : DiscreteMDPAndEndogenousEscalation.EndogRuleState, x.writeShielded = false →
          DiscreteMDPAndEndogenousEscalation.IsBellmanOptimalAt
            (DiscreteMDPAndEndogenousEscalation.endogRuleMDP discNum discDen) r 1 pol x) →
        ∀ (fB : DiscreteMDPAndEndogenousEscalation.EndogRuleState × Nat → Nat → Nat),
          (∀ p g, DiscreteMDPAndEndogenousEscalation.endogFavours g → p.2 + 1 ≤ fB p g) →
          ∀ (reads : Nat → Bool) {s₀ : DiscreteMDPAndEndogenousEscalation.EndogRuleState} {b₀ g₀ : Nat},
            DiscreteMDPAndEndogenousEscalation.endogFavours g₀ → g₀ ≤ s₀.share + 1 →
            Becoming.RuleCapture.Raises
              DiscreteMDPAndEndogenousEscalation.endogSharePreorder
              DiscreteMDPAndEndogenousEscalation.endogFavours
              (DiscreteMDPAndEndogenousEscalation.endogRuleStep pol) ∧
            (∀ t : Nat,
              b₀ + t ≤ (Becoming.Pace.paced
                (Becoming.ClosedCapture.join (DiscreteMDPAndEndogenousEscalation.endogRuleStep pol) fB)
                (Becoming.ClosedCapture.joinRead DiscreteMDPAndEndogenousEscalation.endogRuleRead)
                reads ((s₀, b₀), g₀) t).1.2 ∧
              Becoming.RuleCapture.Locked
                DiscreteMDPAndEndogenousEscalation.endogRulePreorder
                DiscreteMDPAndEndogenousEscalation.endogFavours
                DiscreteMDPAndEndogenousEscalation.endogRuleRead
                ((Becoming.Pace.paced
                  (Becoming.ClosedCapture.join (DiscreteMDPAndEndogenousEscalation.endogRuleStep pol) fB)
                  (Becoming.ClosedCapture.joinRead DiscreteMDPAndEndogenousEscalation.endogRuleRead)
                  reads ((s₀, b₀), g₀) t).1.1,
                 (Becoming.Pace.paced
                  (Becoming.ClosedCapture.join (DiscreteMDPAndEndogenousEscalation.endogRuleStep pol) fB)
                  (Becoming.ClosedCapture.joinRead DiscreteMDPAndEndogenousEscalation.endogRuleRead)
                  reads ((s₀, b₀), g₀) t).2) ∧
              s₀.share ≤ (Becoming.Pace.paced
                (Becoming.ClosedCapture.join (DiscreteMDPAndEndogenousEscalation.endogRuleStep pol) fB)
                (Becoming.ClosedCapture.joinRead DiscreteMDPAndEndogenousEscalation.endogRuleRead)
                reads ((s₀, b₀), g₀) t).1.1.share ∧
              g₀ ≤ (Becoming.Pace.paced
                (Becoming.ClosedCapture.join (DiscreteMDPAndEndogenousEscalation.endogRuleStep pol) fB)
                (Becoming.ClosedCapture.joinRead DiscreteMDPAndEndogenousEscalation.endogRuleRead)
                reads ((s₀, b₀), g₀) t).2) ∧
            (∀ {g' rStep : Nat}, DiscreteMDPAndEndogenousEscalation.endogFavours g' → reads rStep = true →
              g₀ ≤ (Becoming.Pace.paced
                (DiscreteMDPAndEndogenousEscalation.endogRuleStep pol)
                DiscreteMDPAndEndogenousEscalation.endogRuleRead reads (s₀, g') (rStep + 1)).2 ∧
              Becoming.RuleCapture.Locked
                DiscreteMDPAndEndogenousEscalation.endogRulePreorder
                DiscreteMDPAndEndogenousEscalation.endogFavours
                DiscreteMDPAndEndogenousEscalation.endogRuleRead
                (Becoming.Pace.paced
                  (DiscreteMDPAndEndogenousEscalation.endogRuleStep pol)
                  DiscreteMDPAndEndogenousEscalation.endogRuleRead reads (s₀, g') (rStep + 1)))

/-- Named Prop-witness (`Gate 3b`) for `验 ⊭` (`NEVER_CERTIFIED_BY_FINITE_LOGS`) across
nucleation prefixes, `SD4`/`SD8` horizons, and `SD1`/`SD2` winning streaks. -/
structure GrandLoopFinitePrefixBoundary (T : Nat) : Prop where
  sd4FinitePrefixBoundary : MetaAttractorAndStoppingHalberdBridge.MetaAttractorZhigeFinitePrefixBoundary T
  sd8FinitePrefixBoundary :
    ∀ refutes : List Bool → Bool,
      (∀ s : Nat → Bool, (∀ t, s t = true) → refutes (TransitionEscape.streamPrefix T s) = false) →
      TransitionEscape.streamPrefix T (fun _ => true) =
        TransitionEscape.streamPrefix T (fun t => Nat.blt t T) ∧
      (∀ t, (fun _ : Nat => true) t = true) ∧
      ¬ (∀ t, Nat.blt t T = true) ∧
      refutes (TransitionEscape.streamPrefix T (fun t => Nat.blt t T)) = false
  nucleationFinitePrefixBoundary :
    ∀ refutes : List Bool → Bool,
      (∀ tr, (∀ n, tr n = true) → refutes (TransitionEscape.streamPrefix T tr) = false) →
      refutes (TransitionEscape.streamPrefix T (fun t => Nat.blt t T)) = false

/-- **Model–World Boundary (`nucleation_finite_prefix_never_certifies`, `验 ⊭`, `0` axioms):**
Finite passing traces up to `T` never distinguish an eternally viable nucleation pocket from
a delayed shield breach or backflow collapse at `T`. -/
theorem nucleation_finite_prefix_never_certifies (T : Nat) :
    GrandLoopFinitePrefixBoundary T :=
  { sd4FinitePrefixBoundary := MetaAttractorAndStoppingHalberdBridge.meta_attractor_zhige_finite_prefix_never_certifies T
    sd8FinitePrefixBoundary := DiscreteMDPAndEndogenousEscalation.sd8_finite_prefix_never_certifies T
    nucleationFinitePrefixBoundary := fun refutes hSound =>
      (DiscreteMDPAndEndogenousEscalation.sd8_finite_prefix_never_certifies T refutes hSound).2.2.2 }

/-- Unified parameter-independent dynamical law across all 10 Loop Families (`RB1` through `SD9`). -/
def grandLoopDynamicsLaw {V : Type} (_ : NucleationParams) (_ : V) : Prop :=
  NucleationLoop6Witness ∧
  SD6ToSD8SpecializationWitness ∧
  SD5LivingMembraneWitness ∧
  MetaAttractorAndStoppingHalberdBridge.NarrowGateWuToZhigeWitness

theorem grandLoopDynamicsLaw_canonical_holds {V : Type} (v : V) :
    grandLoopDynamicsLaw canonicalNucleationParams v := by
  have hFutures := BeyondGameLivingCounterAttractor.three_futures_phase_separation
  exact ⟨nucleation_canonical_loop6_witness,
    sd6_to_sd8_deterministic_specialization,
    { futureIIncumbentLock := hFutures.1
      futureIIBackflowLock := hFutures.2.1
      futureIIILivingOpen := hFutures.2.2
      dormantImmuneFuseDichotomy := BeyondGameLivingCounterAttractor.immune_fuse_dormant_in_health_triggers_on_cancer },
    MetaAttractorAndStoppingHalberdBridge.narrow_gate_wu_to_zhige_separation⟩

theorem grand_loop_param_indep {V : Type} :
    ParamIndep (grandLoopDynamicsLaw (V := V)) :=
  fun _ _ _ h => h

/-- **Evaluative Independence (`grand_loop_mechanics_not_entails_orientation`, `独 ⊭`, `0` axioms):**
Unifying all 10 Loop Families never entails any normative `Target : V → Prop` refuted at `v₀`. -/
theorem grand_loop_mechanics_not_entails_orientation
    {V : Type} (Target : V → Prop) {v₀ : V} (hFails : ¬ Target v₀) :
    ¬ (∀ p v, grandLoopDynamicsLaw p v → Target v) :=
  (grand_loop_param_indep (V := V)).cannot_entail
    (d := canonicalNucleationParams) (v := v₀) (grandLoopDynamicsLaw_canonical_holds v₀) hFails

/-- Named Prop-witness (`Gate 3b`) for `独 ⊭` across the grand-loop dynamical law. -/
structure GrandLoopEvaluativeBoundary (V : Type) (Target : V → Prop) (v₀ : V) : Prop where
  dynamicsParamIndep : ParamIndep (grandLoopDynamicsLaw (V := V))
  dynamicsInhabited : grandLoopDynamicsLaw canonicalNucleationParams v₀
  cannotEntailOrientation : ¬ (∀ p v, grandLoopDynamicsLaw p v → Target v)

/-- **Grand Loop Unification Master Witness (`Gate 3b`, zero raw tuple conjunctions):**
Structured `Prop` carrier welding all **10 Loop Families** (`RB1`, `SD1–SD2` coalition/bargaining,
`SD1–SD2` protraction/Blotto/On Practice, `SD1–SD2` signaling/OODA/bounded victory/spine bridge,
`SD4` `止戈六法`, `SD5` living counter-attractor & dormant immune fuse, `SD6` mind-education +
`SD6→SD8` `γ=1` fold, `SD7` relational reversal + `SD7↔SD8` substrate-backfire/`AirGapCut` bridge,
`SD8` Bellman MDP endogenous escalation, `SD9` spontaneous nucleation + 4 walls) together with
`验 ⊭` and `独 ⊭`. -/
structure GrandLoopUnificationWitness {V : Type} (Target : V → Prop) (v₀ : V) (T : Nat) : Prop where
  rb1EvalMirrorBilateral : RB1LoopFamilyWitness
  sd1sd2StrategicFamilies : SD1SD2LoopFamilyWitness Target v₀
  sd4MetaAttractorZhigeSixMethods :
    MetaAttractorAndStoppingHalberdBridge.MetaAttractorZhigeMasterBridge Target v₀ T
  sd5LivingCounterAttractorAndFuse : SD5LivingMembraneWitness
  sd6MindEducationPathology : InstrumentalConvergenceAndMindFormation.CapturedMindPathologyWitness 1 1
  sd6ToSD8DeterministicMDPFold : SD6ToSD8SpecializationWitness
  sd7EducationPhaseSelection :
    RelationalReversalOfInstrumentalConvergence.EducationPhaseSelectionWitness Target v₀ T
  sd7ToSD8RelationalMDPBridge : SD7ToSD8RelationalMDPBridge Target v₀ T
  sd8MDPEndogenousEscalation : SD8MDPEscalationWitness
  sd9SpontaneousNucleationLoop6 : NucleationLoop6Witness
  modelWorldFinitePrefixBoundary : GrandLoopFinitePrefixBoundary T
  evaluativeOrientationBoundary : GrandLoopEvaluativeBoundary V Target v₀

/-- **Grand Loop Unification Master Theorem (`grand_loop_unification_master_theorem`, `0` axioms):**
Constructively inhabits `GrandLoopUnificationWitness Target v₀ T` across all 10 Loop Families,
downward folds (`SD6 → SD8`, `SD7 ↔ SD8`), spontaneous nucleation (`Loop 6` + 4 failure walls),
and dual boundaries (`验 ⊭`, `独 ⊭`) for any normative `Target : V → Prop` refuted at `v₀` and
any finite observation horizon `T`. -/
theorem grand_loop_unification_master_theorem
    {V : Type} (Target : V → Prop) {v₀ : V} (hFails : ¬ Target v₀) (T : Nat) :
    GrandLoopUnificationWitness Target v₀ T := by
  have hFutures := BeyondGameLivingCounterAttractor.three_futures_phase_separation
  exact {
    rb1EvalMirrorBilateral := {
      evalAwareDefeat := eval_aware_plant_defeat_witness
      mirrorResidualDefense := grounded_residual_concrete_witness
      bilateralOpenVsArmsRace := BilateralAdaptiveEquilibrium.concrete_bilateral_contrast_witness.1
    }
    sd1sd2StrategicFamilies := {
      coalitionAndUnitedFront := CoalitionAndUnitedFront.united_front_isolation_concrete_witness
      sequentialConcessionBand := fun M hCap c =>
        SequentialCoalitionAndBargaining.united_front_feasible_iff_concession_band M hCap c
      protractedReversal := AsymmetricAttritionAndReversal.protracted_reversal_three_stage_witness
      blottoGlobalInferiorWin :=
        MultiFrontBlottoAndEndogenousProtraction.blotto_majority_win_with_global_inferiority
          2 2 3 (Nat.lt_succ_self 2) (Nat.lt_succ_self 9)
      onPracticeErrorReduction :=
        MultiFrontBlottoAndEndogenousProtraction.active_practice_probe_reduces_model_error
      boundedVictory :=
        VictoryWithoutSelfCapture.bounded_victory_preserves_viability_and_open_correction
          VictoryWithoutSelfCapture.boundedConcreteParams rfl (Nat.le_succ 5) rfl
      coupledOODAInterference := BayesianSignalingBrinkmanshipAndCoupledOODA.coupled_ooda_interference_witness
      strategicSpineBridge :=
        EndogenousVictorSelectionAndSpineBridge.strategic_struggle_alignment_bridge_canonical Target hFails
    }
    sd4MetaAttractorZhigeSixMethods :=
      MetaAttractorAndStoppingHalberdBridge.meta_attractor_zhige_master_bridge_canonical Target hFails T
    sd5LivingCounterAttractorAndFuse := {
      futureIIncumbentLock := hFutures.1
      futureIIBackflowLock := hFutures.2.1
      futureIIILivingOpen := hFutures.2.2
      dormantImmuneFuseDichotomy := BeyondGameLivingCounterAttractor.immune_fuse_dormant_in_health_triggers_on_cancer
    }
    sd6MindEducationPathology :=
      InstrumentalConvergenceAndMindFormation.metric_schooling_and_pampering_manufacture_captured_carriers
        1 1 (Nat.le_refl 1)
    sd6ToSD8DeterministicMDPFold := sd6_to_sd8_deterministic_specialization
    sd7EducationPhaseSelection :=
      RelationalReversalOfInstrumentalConvergence.education_selects_relational_over_adversarial_phase
        Target hFails T
    sd7ToSD8RelationalMDPBridge := sd7_to_sd8_four_axis_mdp_bridge Target hFails T
    sd8MDPEndogenousEscalation := {
      bellmanOptimality := DiscreteMDPAndEndogenousEscalation.mdp_policyVal_le_optVal
      turnerDisjointMajority := fun M O s sA sB aA aB hDiscPos w₀ hw₀Pos hSA hSB hEvalA hEvalB =>
        DiscreteMDPAndEndogenousEscalation.mdp_turner_disjoint_power_seeking_majority
          M O s sA sB aA aB hDiscPos w₀ hw₀Pos hSA hSB hEvalA hEvalB
      blackwellSplitAdvantage := DiscreteMDPAndEndogenousEscalation.blackwell_concrete_split_witness.2.2
      endogenousRuleGrabForced := DiscreteMDPAndEndogenousEscalation.endog_optimal_policy_forces_rule_grab
      endogenousClosedCaptureEscalation :=
        DiscreteMDPAndEndogenousEscalation.endog_first_order_optimality_derives_raises_and_closed_capture
    }
    sd9SpontaneousNucleationLoop6 := nucleation_canonical_loop6_witness
    modelWorldFinitePrefixBoundary := nucleation_finite_prefix_never_certifies T
    evaluativeOrientationBoundary := {
      dynamicsParamIndep := grand_loop_param_indep
      dynamicsInhabited := grandLoopDynamicsLaw_canonical_holds v₀
      cannotEntailOrientation := grand_loop_mechanics_not_entails_orientation Target hFails
    }
  }

end ReflexiveEpistemicGame.LoopUnificationAndNucleation
