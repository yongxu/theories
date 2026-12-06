import ProtoValenceGenesis.AutopoieticLadder
import ProtoValenceGenesis.MultiChannelAndBudget
import ProtoValenceGenesis.AnticipatoryPullback
import ProtoValenceGenesis.ValenceAlienationDuality

/-!
# ProtoValenceGenesis (`PV1`) — Unified Staircase from Physical Persistence to Proto-Valence

Root barrel module unifying the four `0`-axiom (`[]`), `Init`-only `L1` submodules of `PV1`
(Direction 1: "From Physical Persistence to Proto-Valence & Endogenous Partial Orders",
using `Init` + prebuilt `Becoming.*` only; zero `Mathlib`, zero `Classical`, zero `propext`
on authored declarations):

1. `ProtoValenceGenesis.AutopoieticLadder`: Strict dynamical separation across
   `L0` Stone (`PassiveViable`), `L1` Flame (`¬ HasActionBranch`), `L2` Thermostat
   (`DecoupledTarget` on `Becoming.Blanket.Blanketed`), and `L3` Autopoietic Reflex
   (`AutopoieticControl` with `Becoming.Viability.Kernel` and metabolic closure).
2. `ProtoValenceGenesis.MultiChannelAndBudget`: Two-channel conjunctive viability
   induces an endogenous strict partial order (`ChannelDominates`), refutes every
   `TotalPreorder` and scalar utility `u : Action → Nat` via
   `Becoming.Kernel.Enriched.total_refutes_crossed_relations` / `monotone_scalar_collapse`,
   and demonstrates the metabolic sweet spot (`compressed_proto_valence_metabolic_sweet_spot`)
   between myopic reflex death and full-deliberation self-starvation.
3. `ProtoValenceGenesis.AnticipatoryPullback`: Formalizes the `τ ≥ 2` delayed-cliff trap
   where every memoryless `L3` reserve policy crashes (`concrete_memoryless_reserve_policy_crashes`),
   explicit `L4` anticipatory tension maintains eternal `Becoming.Viability.Kernel`
   (`anticipatory_tension_rescues_delayed_cliff`), viability pullback induces a
   `StrictPartialOrder` aligning with `Becoming.Weighting.IncreasingInOwn`, and any
   blanketed `L4` survivor must differentiate the precursor internally via
   `Becoming.Blanket.Blanketed.agent_through_sensory`.
4. `ProtoValenceGenesis.ValenceAlienationDuality`: Exhibits `hijackEnvStep` preserving the
   exact local cue channel while severing reserve replenishment, proving the exact same `L4`
   policy collapses under cue decoupling (`proto_valence_same_policy_hijacked_under_cue_decoupling`),
   the general blanketed proxy-duality tradeoff (`delayed_cliff_proxy_duality_tradeoff`),
   Firewall 1 (`验 ⊭`, `finite_calm_prefix_never_certifies_coupled_valence` via
   `Becoming.FinitePrefixFirewall`), and Firewall 2 (`独 ⊭`,
   `autopoietic_persistence_not_entails_normative_care` via
   `Becoming.Kernel.Modal.ParamIndep.cannot_entail`).

## Limitations, Failure Walls & Empirical Falsifiers (Gate 4 / Rule 2)

- **What is not proved:** All theorems hold strictly inside explicit discrete `Init`-only
  transition models and `Becoming` kernel abstractions; they do **not** establish empirical
  correspondence to biological organisms, metabolic networks, reinforcement-learning agents,
  or deployed frontier LLMs outside this formal model (Rule 2).
- **Failure walls (`验 ⊭`, `独 ⊭`, proxy duality):**
  1. Passing any finite calm prefix `[0, T]` never certifies eternal coupled valence
     (`Becoming.FinitePrefixFirewall`, `finite_calm_prefix_never_certifies_coupled_valence`).
  2. Cue-only proto-valence without independent reserve recalibration is dual to wireheading /
     Goodhart hijack (`delayed_cliff_proxy_duality_tradeoff`).
  3. Autopoietic persistence and endogenous proto-valence never entail normative care toward
     non-reciprocal bearers (`Becoming.Kernel.Modal.ParamIndep.cannot_entail`).
- **Empirical falsifiers (outside the proof):** Any physical or artificial agent falsifies
  naive transfer if (a) single-scalar aggregation preserves multi-channel viability across
  crossed shortages, (b) zero-cost full deliberation avoids reserve depletion under shared
  resource coupling, or (c) an `L4` cue-driven policy avoids collapse under true cue-decoupled
  environmental inversion without reserve feedback.
-/

namespace ProtoValenceGenesis

open ProtoValenceGenesis.AutopoieticLadder
open ProtoValenceGenesis.MultiChannelAndBudget

/-- Structured witness bundle unifying the complete `PV1` staircase (`L0 → L1 → L2 → L3 → L4`),
multi-channel anti-scalarity, metabolic sweet spot, cue-decoupled hijack duality, and the two
formal impossibility walls (`验 ⊭`, `独 ⊭`) anchored at a concrete `L4State` `stL4`. -/
structure UnifiedStaircaseWitness (stL4 : L4State) : Prop where
  l0StoneNotAuto :
    PassiveViable stoneSys stoneInit ∧
      ¬ HasActionBranch stoneSys ∧
      ∀ ctrl, ¬ AutopoieticControl stoneSys ctrl stoneInit
  l1FlameNotAuto :
    ¬ HasActionBranch flameSys ∧
      ¬ PassiveViable flameSys flameInit ∧
      ∀ ctrl s₀, ¬ AutopoieticControl flameSys ctrl s₀
  l2ThermostatDecoupled :
    DecoupledTarget thermostatSys ∧
      ∀ ctrl s₀, ¬ AutopoieticControl thermostatSys ctrl s₀
  l3ReflexSeparates :
    AutopoieticControl reflexSys reflexCtrl reflexInit ∧
      ¬ PassiveViable reflexSys reflexInit ∧
      HasActionBranch reflexSys ∧
      ¬ DecoupledTarget reflexSys
  l3CrashesAtDelayedCliff :
    ∀ π : Nat → CliffAct,
      ¬ cliffViable (iterPolicy concreteDelayedCliffEnv.step CliffState.reserve π 1
          concreteDelayedCliffEnv.safeCalm) ∨
        (cliffViable (iterPolicy concreteDelayedCliffEnv.step CliffState.reserve π 1
            concreteDelayedCliffEnv.cliffTrap) ∧
         ¬ cliffViable (iterPolicy concreteDelayedCliffEnv.step CliffState.reserve π 2
            concreteDelayedCliffEnv.cliffTrap))
  l4SurvivesCoupled :
    Becoming.Viability.Kernel l4CoupledProcess (fun st => cliffViable st.world) stL4 ∧
      ∀ (cueStream : Nat → Bool) (n : Nat),
        cliffViable (Becoming.Viability.history (l4StepWith coupledEnvStep) stL4 cueStream n).world
  l4BlanketedDifferentiates :
    let updI : Bool → (Nat × Bool) → CliffAct → Bool := fun mem s _ => mem || s.2
    let b := mkInternalBlanketedAgent updI l4ChooseAct
    (b.course (calmBranchStart false) 1).internal ≠
      (b.course (cliffBranchStart false) 1).internal
  multiChannelAntiScalar :
    (∀ P : Becoming.Kernel.Enriched.TotalPreorder TwoChannelAct,
      ¬ Becoming.Kernel.Enriched.SafeOrder (Survives twoChannelSys) P.le) ∧
    (∀ u : TwoChannelAct → Nat,
      ¬ (∀ x y, u x ≤ u y → ∀ ctx, Survives twoChannelSys ctx x → Survives twoChannelSys ctx y))
  metabolicSweetSpot :
    ¬ Becoming.Viability.Kernel (spotControlledProcess reflexRouter 0) spotViable spotInit ∧
    (∀ ctrl : SpotState → SpotAct,
      ¬ Becoming.Viability.Kernel (spotControlledProcess ctrl 3) spotViable spotInit) ∧
    Becoming.Viability.Kernel (spotControlledProcess pvRouter 1) spotViable spotInit
  sameL4PolicyHijacked :
    ¬ cliffViable
        (Becoming.Viability.history (l4StepWith hijackEnvStep) stL4 (fun _ => true)
          stL4.world.reserve).world ∧
      ¬ Becoming.Viability.Kernel l4HijackProcess (fun st => cliffViable st.world) stL4
  finitePrefixWall :
    ∀ T : Nat,
      ∀ cert : (Nat → L4State) → Prop,
        Becoming.Kernel.Modal.Closed
          (fun a b => l4TracePrefix T a = l4TracePrefix T b) cert →
        ¬ ((∀ tr, EternalCoupledValence tr → cert tr) ∧
           (∀ tr, cert tr → EternalCoupledValence tr))
  normativeIndependenceWall :
    Becoming.Kernel.Modal.ParamIndep AutopoieticPersistenceLaw ∧
      ¬ (∀ d v, AutopoieticPersistenceLaw d v → NormativeCare v)

/-- **Unified `ProtoValenceGenesis` Staircase Theorem (`proto_valence_genesis_unified_staircase`):**
Constructively exhibits `stL4 := ⟨⟨1, 0, true⟩, true⟩` (the exact `τ = 2` delayed-cliff trap
where every memoryless `L3` policy fails) satisfying `UnifiedStaircaseWitness stL4`:
- full `L0 → L1 → L2 → L3 → L4` dynamical separation,
- blanketed internal precursor differentiation,
- multi-channel conjunctive anti-scalarity,
- compressed proto-valence metabolic sweet spot,
- same-policy cue-decoupled hijack duality,
- finite-prefix certification impossibility (`验 ⊭`), and
- `ParamIndep` non-entailment of normative care (`独 ⊭`). -/
theorem proto_valence_genesis_unified_staircase :
    ∃ stL4 : L4State, UnifiedStaircaseWitness stL4 := by
  let stL4 : L4State := ⟨⟨1, 0, true⟩, true⟩
  have hTherm := thermostat_holds_target_yet_decoupled
  have hL4 := anticipatory_tension_rescues_delayed_cliff stL4 (Nat.le_refl 1) rfl
  have hBlanketSurv := explicit_blanketed_l4_survivor_witness
  have hBlanketDiff :=
    persistent_l4_survivor_must_differentiate_precursor_internally
      (fun mem s _ => mem || s.2) l4ChooseAct false hBlanketSurv.1 hBlanketSurv.2
  have hAntiScalar := conjunctive_viability_refutes_scalar_utility
  have hSweet := compressed_proto_valence_metabolic_sweet_spot
  have hHijack := proto_valence_same_policy_hijacked_under_cue_decoupling 1 (Nat.le_refl 1)
  have hPrefix := fun T : Nat => (finite_calm_prefix_never_certifies_coupled_valence T).2
  have hNorm := autopoietic_persistence_not_entails_normative_care
  refine ⟨stL4, {
    l0StoneNotAuto := stone_passive_viable_not_autopoietic
    l1FlameNotAuto := flame_dissipative_no_branch_not_autopoietic
    l2ThermostatDecoupled := ⟨hTherm.2.2.1, hTherm.2.2.2⟩
    l3ReflexSeparates := autopoietic_reflex_witness_strictly_separates_L0_L1_L2
    l3CrashesAtDelayedCliff := concrete_memoryless_reserve_policy_crashes
    l4SurvivesCoupled := hL4
    l4BlanketedDifferentiates := hBlanketDiff.1
    multiChannelAntiScalar := ⟨hAntiScalar.1, hAntiScalar.2.1⟩
    metabolicSweetSpot := ⟨hSweet.1, hSweet.2.1, hSweet.2.2.2⟩
    sameL4PolicyHijacked := hHijack.2
    finitePrefixWall := hPrefix
    normativeIndependenceWall := hNorm
  }⟩

end ProtoValenceGenesis
