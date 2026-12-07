import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import OpenCarrierIdentity.SplitMergeLineage
import OpenCarrierIdentity.IdentityPhaseBoundary
import OpenCarrierIdentity.OpenCarrierWidening
import OpenCarrierIdentity.MixedTradeoffScale

/-!
# OpenCarrierIdentity — Carrier-Independent Split-Merge Lineage, Identity Dissolution, Relational Widening, & Mixed-Part Tradeoff Scale (`Row OCB1` + `Row OCB2`)

Strictly `0`-axiom (`[]`), `100%` pure `Init`-only `L1` root barrel (`0` `propext`, `0`
`Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` warnings; zero `Mathlib`, zero
`UniversalKernel`, zero `QuantumOperatorLayer`).

Unites four `0`-axiom `Init`-only submodules closing the open formal parts of `08-METHOD.md`
Items 5 (*what widening compares across mixed parts, explicit tradeoff premises without hiding in
inclusion, renewal capacity, and relational richness*) and 8 (*continuations and identity when
carriers change, split, or merge*):
1. **`OpenCarrierIdentity.SplitMergeLineage`:**
   - Arbitrary type-changing step transitions `CarrierStep C₁ C₂` via bare relational spans
     `link : C₁ → C₂ → Prop` (no fixed ambient carrier type, no forced bijection).
   - Heterogeneous composition `SpanComp`, multi-step type-indexed `LineageChain` & `LineageTrace`,
     associativity/identity/converse laws, structural birth/death/split/merge/chimeric classifiers,
     `Modal.Closed` inheritance bridge, and heterogeneous cardinality-shift separation
     (`heterogeneous_no_fixed_bijection`).
2. **`OpenCarrierIdentity.IdentityPhaseBoundary`:**
   - Exact `OrderedScale` double-sum reserve conservation (`weighted_span_reserve_conserved`,
     `weighted_chain_reserve_conserved`, `weighted_span_reserve_le`) across arbitrary splits,
     merges, and chimeric recombinations.
   - Functional-ancestor preservation on split trees (`unique_backward_section_iff_no_merge`,
     `splitTree_chain_preserves_unique_ancestor`) vs. forward propagation of merge ambiguity
     (`merge_ambiguity_breaks_unique_ancestor`).
   - Heterogeneous orbit coherence (`heterogeneous_coset_law`, `conservation_span_fixed_iff`)
     recovering `Becoming.World.fixed_iff` on the degenerate fixed-carrier slice
     (`world_fixed_iff_from_conservation_span`).
   - Sharp **Identity Dissolution Wall** (`symmetric_split_merge_dissolves_unique_provenance`,
     `merge_bottleneck_dissolves_injective_tracking`, `identity_phase_boundary_witness_holds`).
3. **`OpenCarrierIdentity.OpenCarrierWidening`:**
   - Carrier-independent relational embeddings (`IsFaithfulRelEmbed`, `PullbackAdmissible`,
     `RelAdmitsEmbed`, `RelWidens`) and exact pullback preservation of `Modal.Closed` and
     `Viability.Certificate` (`closed_preserved_under_pullback_widening`,
     `viability_certificate_pullback`).
   - Subtraction-free carrier-independent renewal capacity (`RelationalTurnoverProfile`,
     `FloorSafe`, `SurplusAtLeast`, `StrictRelationalCapacityWidens`,
     `faithfulCapacityEmbedding_mono`, `ProfileIso.invariants_eq`).
   - Sharp **Mixed-Turnover Incomparability Wall**
     (`heterogeneous_turnover_separates_widening_from_subset_inclusion`).

4. **`OpenCarrierIdentity.MixedTradeoffScale` (`Row OCB2`):**
   - 3-axis explicit non-scalar partial order (`ThreeAxisLe`, `ThreeAxisStrict`) combining `J1`
     basic-floor priority (`Becoming.Lexical`), carrier-independent renewal capacity
     (`OpenCarrierWidening`), and structural relational richness (`relClasses`, `ctxSurvives`).
   - Sharp mixed-part incomparability zone (`mixed_parts_incomparable_without_explicit_premise`)
     and anti-scalarity wall via `Becoming.Kernel.Enriched.total_refutes_crossed_relations`
     (`anti_scalarity_wall_holds`).
   - Constructive iff characterization under explicit declared tradeoff premises
     (`every_positive_tradeoff_strict_iff_pareto`, `declared_premise_compares_iff`) strictly
     separated from subset inclusion (`tradeoffBetter_separated_from_subset_inclusion`), plus
     `验 ⊭` (`FinitePrefixFirewall`) and `独 ⊭` (`EvaluativeIndependence` / `ParamIndep`) walls.

## Scope & Limitations (Rule 2 Admission Card)

- **Proved inside this package:** Constructive algebraic, provenance, orbit, pullback-viability,
  and relational-capacity theorems over explicit `Init`-only `CarrierStep`, `WeightedSpan`,
  `CarrierBijection`, `CarrierRelSystem`, and `RelationalTurnoverProfile` models.
- **Explicit package disjointness:** `OpenCarrierIdentity` (`Row OCB1`) formalizes
  **arbitrary type-changing spans and carrier-independent relational widening** (`CarrierStep C₁ C₂`,
  `IdentityPhaseBoundary`, `IsFaithfulRelEmbed`), remaining strictly disjoint from `WG1`
  (`OpenCarrierEmergence`, which models fixed-signature `Nat`-indexed `OpenCarrierWeb Form Cond`
  families), `RB1` (`ReflexiveEpistemicGame`), `PV1`, `CS1` (`CompressionSpillover`), `OC1`
  (`OrderCondensation`), `ISW1` (`IntersubjectiveScopeWidening`), `IT12`, `KD1`
  (`Becoming.Kernel.*`), and `CFP9b`.
- **Not proved & failure walls (Rule 2):**
  1. *Empirical correspondence wall:* Checking these Lean theorems never establishes that any
     biological lineage, organismal chimera, or deployed multi-agent system satisfies
     `SpanReserveBalanced`, `NoMergeAmbiguity`, `IsFaithfulRelEmbed`, or `FloorSafe`.
  2. *Model–World boundary (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`):* Finite passing prefixes or
     matched finite aggregate counts never certify eternal persistence or canonical provenance
     (`OpenCarrierModelWorldBoundary`, `open_carrier_model_world_finite_prefix_boundary`).
  3. *Evaluative boundary (`独 ⊭`):* Split-merge reserve conservation, ancestor uniqueness, and
     relational capacity widening never entail normative orientation or choices
     (`OpenCarrierEvaluativeBoundary`, `open_carrier_evaluative_param_indep_boundary`,
     `open_carrier_evaluative_not_entails`).
  4. *Discrete arithmetic idealization:* Reserve weights, supply/draw counts, and slice
     cardinalities are modeled over `OrderedScale` / discrete `Nat`.
-/

namespace OpenCarrierIdentity

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.FinitePrefixFirewall

/-! ## §1. Cross-Submodule Bridges Welding Lineage, Phase Boundary, & Widening -/

/-- Lift a homogeneous `CarrierStep C C` with an admission predicate `admits` into a
`CarrierRelSystem C` so pullback-viability and split-merge lineage operate on one object. -/
def stepToRelSystem {C : Type} (S : CarrierStep C C) (admits : C → Prop) :
    CarrierRelSystem C where
  step := S.link
  admits := admits

/-- A `CarrierBijection` preserving `admits`, `step`, `renewing`, `coupled`, `gives`, and `takes`
induces both a `ProfileIso` (`OpenCarrierWidening`) and `TracksSpan` + `UniqueEntitySection` +
`CanonicalProvenanceSection` (`IdentityPhaseBoundary`), welding invariant equality to canonical
provenance. -/
theorem bijection_welds_profile_iso_and_provenance {C₁ C₂ : Type}
    (P₁ : RelationalTurnoverProfile C₁) (P₂ : RelationalTurnoverProfile C₂)
    (φ : CarrierBijection C₁ C₂)
    (hActive : P₂.active = P₁.active.map φ.fwd)
    (hGives : ∀ a, P₁.gives a = P₂.gives (φ.fwd a))
    (hTakes : ∀ a, P₁.takes a = P₂.takes (φ.fwd a))
    (hRenew : ∀ a, P₁.renewing a = P₂.renewing (φ.fwd a))
    (hCoupled : ∀ a₁ a₂, P₁.coupled a₁ a₂ = P₂.coupled (φ.fwd a₁) (φ.fwd a₂))
    (hFloor : P₁.floorNeed = P₂.floorNeed) :
    ProfileInvariantsEq P₁ P₂ ∧
    UniqueEntitySection (functionalStep φ.fwd) φ.fwd ∧
    CanonicalProvenanceSection (functionalStep φ.fwd) φ.bwd :=
  let iso : ProfileIso P₁ P₂ :=
    { mapC := φ.fwd
      invC := φ.bwd
      leftInv := φ.bwd_fwd
      rightInv := φ.fwd_bwd
      active_eq := hActive
      gives_eq := hGives
      takes_eq := hTakes
      renewing_eq := hRenew
      coupled_eq := hCoupled
      floor_eq := hFloor }
  let hSec := bijection_span_admits_sections φ
  ⟨iso.invariants_eq, hSec.1, hSec.2⟩

/-- A balanced `WeightedChain` whose underlying spans have no merge ambiguity (`AllNoMerge`)
jointly conserves total `OrderedScale` reserve across all births/splits AND preserves unique
backward provenance across the collapsed heterogeneous span. -/
theorem weighted_splitTree_conserves_reserve_and_unique_ancestor {V : Type} {M : OrderedScale V}
    (hI : Interchange M) {C₁ C₂ : Type} (ch : WeightedChain V M C₁ C₂)
    (hBal : ch.AllBalanced) (hTree : ch.toLineageChain.AllNoMerge) :
    M.sum ch.startSlice ch.startRes = M.sum ch.endSlice ch.endRes ∧
    UniqueBackwardSection ch.toLineageChain.collapse ∧
    (∀ x₁ x₂ z, Nonempty (LineageTrace ch.toLineageChain x₁ z) →
      Nonempty (LineageTrace ch.toLineageChain x₂ z) → x₁ = x₂) :=
  let hUniq := splitTree_chain_preserves_unique_ancestor ch.toLineageChain hTree
  ⟨weighted_chain_reserve_conserved hI ch hBal, hUniq.1, hUniq.2⟩

/-- A faithful relational embedding `IsFaithfulRelEmbed` whose pullback guard is met along
every step preserves `Becoming.Kernel.Modal.Closed` viability (`OpenCarrierWidening`) across
arbitrary `CarrierStep` transitions viewed as `stepToRelSystem`. -/
theorem span_pullback_preserves_modal_closed {C₁ C₂ : Type}
    (S₁ : CarrierStep C₁ C₁) (S₂ : CarrierStep C₂ C₂)
    (admits₁ : C₁ → Prop) (admits₂ : C₂ → Prop)
    (rel : C₁ → C₂ → Prop)
    (hEmb : IsFaithfulRelEmbed (stepToRelSystem S₁ admits₁) (stepToRelSystem S₂ admits₂) rel)
    {P₂ : C₂ → Prop} (hClosed : Closed S₂.link P₂) :
    Closed S₁.link (pullbackPred rel P₂) :=
  closed_preserved_under_faithfulRelEmbed hEmb hClosed

/-! ## §2. Model–World Finite-Prefix Boundary (`验 ⊭`, `FinitePrefixFirewall`) -/

/-- Exact finite prefix of length `T` extracted from an infinite boolean persistence trace. -/
def carrierTracePrefix : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | n + 1, tr => tr 0 :: carrierTracePrefix n (fun k => tr (k + 1))

/-- Delayed-dissolution trace passing every check up to step `T - 1` (`true`) and failing at `T` (`false`). -/
def delayedDissolutionTrace (T : Nat) : Nat → Bool :=
  fun n => Nat.ble (n + 1) T

theorem carrierTracePrefix_delayed_eq (T : Nat) :
    carrierTracePrefix T (fun _ => true) = carrierTracePrefix T (delayedDissolutionTrace T) := by
  induction T with
  | zero => rfl
  | succ k ih =>
    have hHead : delayedDissolutionTrace (k + 1) 0 = true := rfl
    have hTail : (fun m => delayedDissolutionTrace (k + 1) (m + 1)) = delayedDissolutionTrace k := rfl
    show true :: carrierTracePrefix k (fun _ => true) =
      delayedDissolutionTrace (k + 1) 0 ::
        carrierTracePrefix k (fun m => delayedDissolutionTrace (k + 1) (m + 1))
    rw [hHead, hTail, ih]

theorem delayedDissolutionTrace_at_self (T : Nat) :
    delayedDissolutionTrace T T = false := by
  induction T with
  | zero => rfl
  | succ k ih => exact ih

theorem delayedDissolutionTrace_fails (T : Nat) :
    ¬ (∀ n, delayedDissolutionTrace T n = true) := by
  intro hAll
  have hAt := hAll T
  exact Bool.noConfusion ((delayedDissolutionTrace_at_self T).symm.trans hAt)

set_option genInjectivity false in
/-- Named witness structure (Gate 3b) capturing `验 ⊭` (`NEVER_CERTIFIED_BY_FINITE_LOGS`)
via `Becoming.FinitePrefixFirewall`, paired with matched-aggregate relational incomparability
and finite split-merge provenance dissolution. -/
structure OpenCarrierModelWorldBoundary : Prop where
  finitePrefixCannotCertifyEternal :
    ∀ (T : Nat) (cert : (Nat → Bool) → Prop),
      Closed (fun a b => carrierTracePrefix T a = carrierTracePrefix T b) cert →
      ¬ ((∀ tr, (∀ n, tr n = true) → cert tr) ∧ (∀ tr, cert tr → (∀ n, tr n = true)))
  soundFinitePrefixMonitorPassesDissolution :
    ∀ (T : Nat) (refutes : List Bool → Bool),
      (∀ tr, (∀ n, tr n = true) → refutes (carrierTracePrefix T tr) = false) →
      refutes (carrierTracePrefix T (delayedDissolutionTrace T)) = false
  equalAggregateCountsIncomparable :
    mixedTrajA.activeCount = mixedTrajB.activeCount ∧
    mixedTrajA.renewingCount = mixedTrajB.renewingCount ∧
    ¬ RelationalCapacityWidens mixedTrajA mixedTrajB ∧
    ¬ RelationalCapacityWidens mixedTrajB mixedTrajA
  symmetricMixDissolvesUniqueProvenance :
    ¬ ∃ sec : Bool → Bool, UniqueEntitySection twoStepMixChain.collapse sec

/-- **Model–World Boundary Theorem (`open_carrier_model_world_finite_prefix_boundary`, `0` axioms):**
Establishes `OpenCarrierModelWorldBoundary` via `Becoming.FinitePrefixFirewall`, proving that
finite passing prefixes or matched finite aggregate counts never certify eternal carrier
viability or unique entity provenance (`验 ⊭`). -/
theorem open_carrier_model_world_finite_prefix_boundary :
    OpenCarrierModelWorldBoundary where
  finitePrefixCannotCertifyEternal := fun T cert hCl =>
    (FinitePrefixFirewall.agree_refutes_exact_classifier
      (U := Nat → Bool)
      (Agree := fun a b => carrierTracePrefix T a = carrierTracePrefix T b)
      (TailProp := fun tr => ∀ n, tr n = true)
      (carrierTracePrefix_delayed_eq T)
      (fun _ => rfl)
      (delayedDissolutionTrace_fails T)
      cert hCl).2.2
  soundFinitePrefixMonitorPassesDissolution := fun T refutes hSound =>
    FinitePrefixFirewall.sound_prefix_monitor_passes_bad
      carrierTracePrefix T
      (TailProp := fun tr => ∀ n, tr n = true)
      (carrierTracePrefix_delayed_eq T)
      (fun _ => rfl)
      refutes hSound
  equalAggregateCountsIncomparable :=
    ⟨rfl, rfl, mixedTraj_not_widens_AB, mixedTraj_not_widens_BA⟩
  symmetricMixDissolvesUniqueProvenance :=
    identity_phase_boundary_witness_holds.mix_no_unique_entity_section

/-! ## §3. Evaluative Independence Boundary (`独 ⊭`, `ParamIndep`) -/

/-- Inhabited open-carrier dynamical bundle combining a balanced multi-step `WeightedChain`
with a floor-safe `RelationalTurnoverProfile`. -/
structure OpenCarrierCore : Type 1 where
  StartC : Type
  EndC : Type
  ProfileC : Type
  chain : WeightedChain Nat natOrderedScale StartC EndC
  balanced : chain.AllBalanced
  profile : RelationalTurnoverProfile ProfileC
  floorSafe : profile.FloorSafe

/-- Canonical inhabited `OpenCarrierCore` built from `concreteWeightedMixChain` (`1 → 2 → 1`)
and `newHeteroProfile` (disjoint heterogeneous renewal). -/
def canonicalOpenCarrierCore : OpenCarrierCore where
  StartC := Unit
  EndC := Unit
  ProfileC := NewChannel
  chain := concreteWeightedMixChain
  balanced := concreteWeightedMixChain_conserves_reserve.1
  profile := newHeteroProfile
  floorSafe := by show 1 + 1 ≤ 7; decide

/-- Purely mechanistic open-carrier dynamics law over `OpenCarrierCore`, independent of any
evaluative choice parameter `v : V`. -/
def openCarrierCoreLaw {V : Type} (core : OpenCarrierCore) (_ : V) : Prop :=
  core.chain.AllBalanced ∧
  natOrderedScale.sum core.chain.startSlice core.chain.startRes =
    natOrderedScale.sum core.chain.endSlice core.chain.endRes ∧
  core.profile.FloorSafe

theorem canonicalOpenCarrierCore_holds {V : Type} (v : V) :
    openCarrierCoreLaw canonicalOpenCarrierCore v :=
  ⟨canonicalOpenCarrierCore.balanced,
   weighted_chain_reserve_conserved natOrderedScale_interchange
     canonicalOpenCarrierCore.chain canonicalOpenCarrierCore.balanced,
   canonicalOpenCarrierCore.floorSafe⟩

/-- Parameter independence of `openCarrierCoreLaw` (`Becoming.Kernel.Modal.ParamIndep`). -/
theorem open_carrier_mechanics_param_indep {V : Type} :
    ParamIndep (openCarrierCoreLaw (V := V)) :=
  fun _ _ _ h => h

/-- Explicit `独 ⊭` non-entailment theorem (`ParamIndep.cannot_entail`): split-merge reserve
conservation and floor-safe heterogeneous renewal never entail any evaluative `Target : V → Prop`
that fails at some `v₀`. -/
theorem open_carrier_evaluative_not_entails {V : Type}
    (Target : V → Prop) {v₀ : V} (hFails : ¬ Target v₀) :
    ¬ (∀ core v, openCarrierCoreLaw core v → Target v) :=
  (open_carrier_mechanics_param_indep (V := V)).cannot_entail
    (canonicalOpenCarrierCore_holds v₀) hFails

set_option genInjectivity false in
/-- Named witness structure (Gate 3b) capturing `独 ⊭` (`ParamIndep`) for `OpenCarrierIdentity`. -/
structure OpenCarrierEvaluativeBoundary (V : Type) (Target : V → Prop) (v₀ : V) : Prop where
  mechanicsParamIndep : ParamIndep (openCarrierCoreLaw (V := V))
  mechanicsInhabited : openCarrierCoreLaw canonicalOpenCarrierCore v₀
  admitsRivalNormative : openCarrierCoreLaw canonicalOpenCarrierCore v₀ ∧ ¬ Target v₀
  cannotEntailNormative : ¬ (∀ core v, openCarrierCoreLaw core v → Target v)

/-- **Evaluative Boundary Theorem (`open_carrier_evaluative_param_indep_boundary`, `0` axioms):**
Establishes `OpenCarrierEvaluativeBoundary V Target v₀` for any normative `Target` with a
counter-parameter `v₀`, routed through `Becoming.Kernel.Modal.ParamIndep.admits_rival` and
`ParamIndep.cannot_entail` (`独 ⊭`). -/
theorem open_carrier_evaluative_param_indep_boundary {V : Type}
    (Target : V → Prop) {v₀ : V} (hFails : ¬ Target v₀) :
    OpenCarrierEvaluativeBoundary V Target v₀ where
  mechanicsParamIndep := open_carrier_mechanics_param_indep
  mechanicsInhabited := canonicalOpenCarrierCore_holds v₀
  admitsRivalNormative :=
    (open_carrier_mechanics_param_indep (V := V)).admits_rival
      (canonicalOpenCarrierCore_holds v₀) hFails
  cannotEntailNormative := open_carrier_evaluative_not_entails Target hFails

/-! ## §4. Master Synthesis Witness & Theorem -/

set_option genInjectivity false in
/-- Named `Prop` witness (`Gate 3b`, zero raw tuple conjunctions) welding all three submodules
(`SplitMergeLineage`, `IdentityPhaseBoundary`, `OpenCarrierWidening`) with `验 ⊭`
(`OpenCarrierModelWorldBoundary`) and `独 ⊭` (`OpenCarrierEvaluativeBoundary`). -/
structure OpenCarrierMasterWitness : Prop where
  heterogeneousSizeShift :
    (¬ ∃ f : Bool → Unit, ∀ a b, f a = f b → a = b) ∧
    (¬ ∃ g : Unit → Bool, ∀ y : Bool, ∃ x : Unit, g x = y) ∧
    (∀ b : Bool, heterogeneousSizeShiftChain.collapse.link () (Sum.inr b))
  weightedMixConservesReserve :
    concreteWeightedMixChain.AllBalanced ∧
    natOrderedScale.sum concreteWeightedMixChain.startSlice concreteWeightedMixChain.startRes =
      natOrderedScale.sum concreteWeightedMixChain.endSlice concreteWeightedMixChain.endRes
  splitTreeUniqueAncestor :
    ∀ {C₁ C₂ : Type} (ch : LineageChain C₁ C₂), ch.AllNoMerge →
      UniqueBackwardSection ch.collapse ∧
      (∀ x₁ x₂ z, Nonempty (LineageTrace ch x₁ z) → Nonempty (LineageTrace ch x₂ z) → x₁ = x₂)
  fixedCarrierOrbitRecovered :
    ∀ {w : World} [DecidableEq w.Relatum], w.Balanced → ∀ (t : Nat) (c : w.Relatum),
      ((∀ σ : Reidentify w.Relatum w.Relatum, (w.reidentify σ).Balanced →
          σ.old (t + 1) (σ.new t c) = c) ↔
        ∀ d : w.Relatum, w.web.level (t + 1) d = w.web.level (t + 1) c → d = c)
  identityPhaseBoundary : IdentityPhaseBoundaryWitness
  pullbackClosedViability :
    ∀ {C₁ C₂ : Type} {S₁ : CarrierRelSystem C₁} {S₂ : CarrierRelSystem C₂}
      {rel : C₁ → C₂ → Prop} {P₂ : C₂ → Prop},
      IsFaithfulRelEmbed S₁ S₂ rel → Closed S₂.step P₂ → Closed S₁.step (pullbackPred rel P₂)
  mixedTurnoverIncomparability : MixedTurnoverSeparationWitness
  modelWorldBoundary : OpenCarrierModelWorldBoundary
  evaluativeBoundary : OpenCarrierEvaluativeBoundary Bool (fun b => b = true) false

/-- **Master Synthesis Theorem (`open_carrier_identity_master_synthesis`, `0` axioms):**
Unites arbitrary type-changing split-merge lineage, `OrderedScale` reserve conservation,
split-tree unique provenance vs. symmetric identity dissolution, fixed-carrier orbit recovery,
carrier-independent relational widening & pullback viability, mixed-turnover vs. subset
separation, `验 ⊭` (`FinitePrefixFirewall`), and `独 ⊭` (`ParamIndep`). -/
theorem open_carrier_identity_master_synthesis : OpenCarrierMasterWitness where
  heterogeneousSizeShift := heterogeneous_no_fixed_bijection
  weightedMixConservesReserve := concreteWeightedMixChain_conserves_reserve
  splitTreeUniqueAncestor := fun ch hTree => splitTree_chain_preserves_unique_ancestor ch hTree
  fixedCarrierOrbitRecovered := fun balanced t c =>
    (world_fixed_iff_from_conservation_span balanced t c).2
  identityPhaseBoundary := identity_phase_boundary_witness_holds
  pullbackClosedViability := fun hEmb hCl =>
    closed_preserved_under_faithfulRelEmbed hEmb hCl
  mixedTurnoverIncomparability := heterogeneous_turnover_separates_widening_from_subset_inclusion
  modelWorldBoundary := open_carrier_model_world_finite_prefix_boundary
  evaluativeBoundary :=
    open_carrier_evaluative_param_indep_boundary (fun b : Bool => b = true)
      (fun h => Bool.noConfusion h)

set_option genInjectivity false in
/-- Combined `OCB1 + OCB2` master witness welding `OpenCarrierMasterWitness` with
`MixedTradeoffMasterWitness` (`Row OCB2`). -/
structure OpenCarrierTradeoffMasterWitness : Prop where
  ocb1Master : OpenCarrierMasterWitness
  ocb2MixedTradeoff : MixedTradeoffMasterWitness

/-- **Combined `OCB1 + OCB2` Synthesis Bridge (`open_carrier_tradeoff_master_synthesis`, `0` axioms):**
Unites `OpenCarrierIdentity` (`Row OCB1`) with `OpenCarrierIdentity.MixedTradeoffScale` (`Row OCB2`). -/
theorem open_carrier_tradeoff_master_synthesis : OpenCarrierTradeoffMasterWitness where
  ocb1Master := open_carrier_identity_master_synthesis
  ocb2MixedTradeoff := mixed_tradeoff_scale_master_holds

end OpenCarrierIdentity
