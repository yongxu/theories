import Init
import Becoming.Kernel.Modal
import Becoming.Kernel.Diagonal
import Becoming.FinitePrefixFirewall
import MetamathematicalMinimalBasis.KernelMinimalIndependence
import MetamathematicalMinimalBasis.ConstructiveOracleCalibration
import MetamathematicalMinimalBasis.RelationalExpressibilityLimits
import MetamathematicalMinimalBasis.DenseRestCalibration
import MetamathematicalMinimalBasis.ConstructiveSeparationModels
import MetamathematicalMinimalBasis.UnboundedSettlingAndFilters
import MetamathematicalMinimalBasis.InfiniteSentenceRevision
import MetamathematicalMinimalBasis.ExpressiveMinimalityAndFragment
import MetamathematicalMinimalBasis.GoldAngluinIdentification
import MetamathematicalMinimalBasis.FreeChoicePetriLiveness

/-!
# Metamathematical Minimal Basis (`MetamathematicalMinimalBasis`, Rows `MMB1`, `MMB2`, `I67` & `MMB3`)

Stage 4 (`Row MMB1`) root barrel uniting three strictly `0`-axiom (`[]`, including zero
`propext`, zero `Classical.choice`, zero `Quot.sound`), `Init`-only submodules importing only
`Init` and the `KD1`-disjoint invariant core modules `Becoming.Kernel.Modal`,
`Becoming.Kernel.Diagonal`, and `Becoming.FinitePrefixFirewall` (note: `Becoming.Gluing` is
omitted because it transitively pulls `KD1`-refactored `Becoming.Amounts` and collides on
prebuilt `.olean` internal splitters; cycle gluing is proved self-contained in
`KernelMinimalIndependence`):

- `MetamathematicalMinimalBasis.KernelMinimalIndependence`: constructs the seven-pillar
  mother-basis model `KernelPillarModel` (`P1` modal closure, `P2` dissipative balance,
  `P3` finite-counting turnaround deadline, `P4` parity-cycle gluing consistency,
  `P5` open diagonal unfolding, `P6` finite-prefix non-certification `验 ⊭`, and `P7`
  evaluative parametric independence `独 ⊭`), plus `model_all_holds` and seven separating
  countermodels `model_missing_P1` .. `model_missing_P7` certifying strict pairwise logical
  independence (`kernel_seven_pillars_strictly_independent`).
- `MetamathematicalMinimalBasis.ConstructiveOracleCalibration`: defines Bishop's `LPO` and
  `WLPO`, proves `lpo_implies_wlpo`, establishes constructive equivalences between `LPO`/`WLPO`
  and unbounded-horizon reserve viability / non-eternal refutation dichotomies (including on
  monotone non-increasing runs), and proves constructive finite-horizon decidability without any
  oracle (`bounded_horizon_viability_decidable_without_oracle`, `viableUpToBool_spec`).
- `MetamathematicalMinimalBasis.DenseRestCalibration`: constructively calibrates Item 6's
  *"whether rest over every world in given amounts is, constructively, the absence of an endless
  fall"*, proving `everyRunRests_implies_noEndlessFall`, the dense dyadic halving refutation
  (`dyadic_has_endless_fall`, `dyadic_not_everyRunRests`), constructive `NoEndlessFall` and
  `nat_not_not_rests` without any oracle, and exact `LPO` equivalences
  `everyRunRests_bool_iff_lpo` and `everyRunRests_nat_iff_lpo`.
- `MetamathematicalMinimalBasis.RelationalExpressibilityLimits`: formalizes automorphism-invariance
  non-definability of uncoupled hidden counts `(1, 2)` on `(Bool, twoSiteRel)`
  (`uncoupled_quantity_unreadable_from_relations`), Lawvere/Tarski fixed-syntax diagonal
  undefinability joined to `Becoming.Kernel.Diagonal.Unfolds`
  (`lawvere_diagonal_no_surjective_truth_pred`, `fixed_relational_syntax_undefinability`), and
  constructive finite relational fragment characterization with vs. without an asymmetric anchor
  (`symmetric_two_node_cannot_interpret_ordered_pair`,
  `finite_rel_fragment_pairing_and_bounded_comprehension`).

- `MetamathematicalMinimalBasis.ConstructiveSeparationModels`: fixed-domain `Nat` Kripke (`K2Nat`)
  and topological sheaf (`NInf`, `WedgeNInf`) separations of `WLPO`, `LPO`, `LLPO`, and `MP`,
  together with continuous-modulus and step-indexed diagonal refutations of `WLPORule`/`WLPOChoice`.
- `MetamathematicalMinimalBasis.UnboundedSettlingAndFilters`: settling beyond finite state lists
  (`AtMostChanges` ↔ `LPO`, unbounded `Settles ∨ ¬ Settles` ↔ `LPO2`, `¬ ChangeRecurs → Settles`
  ↔ `MP2`), arbitrary-condition tail characterization (`nonconstant_tail_exists_iff_freeTailRule`,
  `dedekind_infinite_tail_gives_wlpoRule`), and `DecidedNonPrincipalUltrafilter C` tails with no
  least coupling.
- `MetamathematicalMinimalBasis.InfiniteSentenceRevision`: countable infinite-sentence three-valued
  Kleene revision (`omega_limit_is_least_fixed`, `eval3_omega_continuous`, `infChain_never_settles_finitely`,
  `exact_k_undecided_fixed_point`, `infLiarChain_every_fixed_leaves_infinitely_many_undecided`),
  `LPO`/`WLPO` calibration, and `验 ⊭` prefix wall (`infinite_revision_finite_prefix_wall`).
- `MetamathematicalMinimalBasis.ExpressiveMinimalityAndFragment`: bidirectional mutual interpretation
  between `CorpusRelFrag` and `TypedFinVal` (`mutual_interpretation_corpus_fragment_and_typed_init`),
  Cantor/Lawvere unbounded power wall (`no_internal_unbounded_power`), and fixed-benchmark expressive
  minimality with benchmark-relativity boundary (`fixed_seven_pillar_benchmark_minimality`).

## Scope & Limitations (Rule 2 Admission Card)

- **Proved inside this package:** Strict pairwise logical independence of the seven mother
  pillars inside `KernelPillarModel`; exact constructive reverse-mathematics equivalences for
  unbounded viability dichotomies against `LPO` and `WLPO` alongside oracle-free finite-horizon
  decidability; and constructive automorphism, Lawvere/Tarski diagonal, and finite anchored
  pairing/comprehension expressibility theorems inside pure `Init`.
- **What is not proved & failure walls (Rule 2):**
  1. *Empirical correspondence boundary:* Checking these Lean theorems never establishes that any
     actual neural network, physical system, or institution satisfies `KernelPillarModel`,
     `ReserveRun`, or `AnchoredFragmentSpec`.
  2. *Model-world boundary (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`):* No finite passing log
     or horizon-bounded monitor certifies eternal viability (`metamathematical_basis_model_world_boundary`,
     via `Becoming.FinitePrefixFirewall`), and unbounded viability dichotomies require `LPO` or
     `WLPO` oracles unavailable in constructive `Init`.
  3. *Relative minimality:* Logical independence is proved relative to the seven-pillar signature
     of `KernelPillarModel` and does not settle absolute minimality against arbitrary external
     expressive benchmarks or restricted sub-classes where extra coupling axioms are imposed.
  4. *Evaluative boundary (`独 ⊭`):* Purely `ParamIndep` dynamical invariants never entail
     normative selections or values (`metamathematical_basis_evaluative_boundary`, via
     `Becoming.Kernel.Modal.ParamIndep`).
-/

namespace MetamathematicalMinimalBasis

open Becoming.Kernel.Modal
open Becoming.Kernel.Diagonal
open Becoming.FinitePrefixFirewall
open KernelMinimalIndependence
open ConstructiveOracleCalibration
open RelationalExpressibilityLimits
open DenseRestCalibration
open ConstructiveSeparationModels
open UnboundedSettlingAndFilters
open InfiniteSentenceRevision
open ExpressiveMinimalityAndFragment

/-- **Master Witness Structure (`MetamathematicalBasisMasterWitness`, `Gate 3b`-compliant):**
Unites the seven-pillar independence theorem, the constructive `LPO`/`WLPO` vs. finite-horizon
oracle phase boundary, dense rest-vs-endless-fall calibration, bare-relation automorphism blindness,
Lawvere/Tarski open unfolding, symmetric 2-node pair non-separability, and anchored finite
relational pairing/comprehension. -/
structure MetamathematicalBasisMasterWitness : Prop where
  seven_pillar_independence : StrictSevenPillarIndependence
  oracle_phase_boundary : OraclePhaseBoundaryWitness
  dense_rest_calibration : DenseRestCalibrationWitness
  uncoupled_quantity_unreadable :
    ∀ (Ψ : (α : Type) → (α → α → Prop) → α → Nat),
      RelIsoRespects Ψ → UncoupledQuantityUnreadableWitness Ψ
  syntax_open_unfolding : OpenSyntaxUnfoldingObstruction propUnfolding
  symmetric_pair_obstruction : TwoNodeSymmObstruction
  anchored_fragment_characterization : FiniteRelFragmentCharacterization

/-- **Master Synthesis Theorem (`metamathematical_basis_master_synthesis`, `0` axioms):**
Joins all four `MetamathematicalMinimalBasis` submodules into a single `0`-axiom witness. -/
theorem metamathematical_basis_master_synthesis : MetamathematicalBasisMasterWitness where
  seven_pillar_independence := kernel_seven_pillars_strictly_independent
  oracle_phase_boundary := oracle_phase_boundary_calibration
  dense_rest_calibration := dense_rest_calibration_holds
  uncoupled_quantity_unreadable := uncoupled_quantity_unreadable_from_relations
  syntax_open_unfolding := propUnfolding_obstruction
  symmetric_pair_obstruction := symmetric_two_node_cannot_interpret_ordered_pair
  anchored_fragment_characterization := finite_rel_fragment_pairing_and_bounded_comprehension

/-- Equal reserves up to `H` and equal floors define finite-horizon agreement on `ReserveRun`s. -/
def reservePrefixAgree (H : Nat) (r₁ r₂ : ReserveRun) : Prop :=
  (∀ n, n ≤ H → r₁.reserve n = r₂.reserve n) ∧ r₁.floor = r₂.floor

/-- Named `验 ⊭` boundary witness: every finite-horizon prefix allows monotone runs that agree up
to `H` while splitting `EternallyViable`, refuting every `reservePrefixAgree H`-closed exact
classifier via `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`, alongside Pillar 6
refutation of sound monitors on `model_all_holds`. -/
structure ModelWorldBoundaryWitness (H : Nat) : Prop where
  monotone_prefix_split :
    ∃ rGood rBad : ReserveRun,
      MonotoneNonIncreasing rGood ∧
      MonotoneNonIncreasing rBad ∧
      reservePrefixAgree H rGood rBad ∧
      EternallyViable rGood ∧
      ¬ EternallyViable rBad
  prefix_closed_classifier_refuted :
    ∀ cert : ReserveRun → Prop,
      Closed (reservePrefixAgree H) cert →
      ¬ ((∀ r, EternallyViable r → cert r) ∧ (∀ r, cert r → EternallyViable r))
  model_all_holds_monitor_refuted :
    ∀ (monitor : model_all_holds.PrefixCode → Bool),
      (∀ t, model_all_holds.EternalSafe t →
        monitor (model_all_holds.prefixRead model_all_holds.prefixHorizon t) = false) →
      ∃ tBad, ¬ model_all_holds.EternalSafe tBad ∧
        monitor (model_all_holds.prefixRead model_all_holds.prefixHorizon tBad) = false

/-- **`验 ⊭` Model–World Boundary (`metamathematical_basis_model_world_boundary`, `0` axioms):**
Specializes `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier` to `ReserveRun`
prefixes of arbitrary finite horizon `H`, paired with `model_all_holds` Pillar 6 refutation. -/
theorem metamathematical_basis_model_world_boundary (H : Nat) :
    ModelWorldBoundaryWitness H :=
  match finite_prefix_cannot_certify_eternal_viability H with
  | ⟨rGood, rBad, hMGood, hMBad, hEq, hEt, hBr⟩ =>
    have hAgree : reservePrefixAgree H rGood rBad :=
      ⟨fun n hle => (hEq n hle).1, (hEq 0 (Nat.zero_le H)).2⟩
    have hNotEt : ¬ EternallyViable rBad :=
      fun hAll => Nat.not_le_of_gt hBr (hAll (H + 1))
    ⟨⟨rGood, rBad, hMGood, hMBad, hAgree, hEt, hNotEt⟩,
     fun cert hClosed =>
       (agree_refutes_exact_classifier (U := ReserveRun) (Agree := reservePrefixAgree H)
         (TailProp := EternallyViable) hAgree hEt hNotEt cert hClosed).2.2,
     fun monitor hSound =>
       (pillar6_refutes_sound_monitor model_all_holds_p6).1 monitor hSound⟩

/-- Named `独 ⊭` evaluative-boundary witness (`Gate 3b`-compliant): proves no `ParamIndep`
dynamical law entails `Target` across rival parameters, exhibits the rival witness, and
specializes to `model_all_holds`. -/
structure EvaluativeBoundaryWitness {D V : Type} (law : D → V → Prop) (Target : V → Prop)
    (d : D) (v₀ : V) : Prop where
  cannot_entail_target : ¬ (∀ d' v', law d' v' → Target v')
  rival_law_holds : law d v₀
  rival_target_fails : ¬ Target v₀
  seven_pillar_cannot_entail :
    ¬ (∀ d' v', model_all_holds.dynLaw d' v' → model_all_holds.normTarget v')

/-- **`独 ⊭` Evaluative–Dynamical Boundary (`metamathematical_basis_evaluative_boundary`, `0` axioms):**
Applies `Becoming.Kernel.Modal.ParamIndep.cannot_entail` and `ParamIndep.admits_rival` to prove
that no parameter-independent dynamical law can entail a normative target across rival
parameters, instantiated concretely on `model_all_holds`. -/
theorem metamathematical_basis_evaluative_boundary
    {D V : Type} {law : D → V → Prop} (hInd : ParamIndep law)
    {Target : V → Prop} {d : D} {v v₀ : V}
    (hHolds : law d v) (hFails : ¬ Target v₀) :
    EvaluativeBoundaryWitness law Target d v₀ where
  cannot_entail_target := hInd.cannot_entail hHolds hFails
  rival_law_holds := (hInd.admits_rival hHolds hFails).1
  rival_target_fails := (hInd.admits_rival hHolds hFails).2
  seven_pillar_cannot_entail := pillar7_cannot_entail_normative model_all_holds_p7

/-- Named cross-submodule bridge witness (`Gate 3b`-compliant) uniting oracle-free bounded
decidability, Lawvere/Tarski diagonal obstruction, and orbit-invariant non-separability. -/
structure CrossLayerBridgeWitness (r : ReserveRun) (H : Nat) {Code : Type}
    (code : Code → (Code → Prop)) (cert : Bool → Prop) : Prop where
  bounded_spec :
    (viableUpToBool r H = true ↔ ViableUpTo r H) ∧
    (viableUpToBool r H = false ↔ BreachedUpTo r H)
  lawvere_obstruction : LawvereTarskiObstruction code
  orbit_split_refuted :
    ¬ ((∀ b, (twoSiteHiddenCount b = 1) → cert b) ∧
       (∀ b, cert b → (twoSiteHiddenCount b = 1)))

/-- **Cross-Submodule Unification (`metamathematical_basis_cross_layer_bridge`, `0` axioms):**
Unites constructive finite-horizon decidability (`viableUpToBool_spec`), Lawvere/Tarski
diagonal incompleteness (`lawvere_diagonal_no_surjective_truth_pred`), and orbit-invariant
non-separability (`automorphism_invariant_pred_cannot_separate_orbit`) via
`Becoming.FinitePrefixFirewall`. -/
theorem metamathematical_basis_cross_layer_bridge
    (r : ReserveRun) (H : Nat) {Code : Type} (code : Code → (Code → Prop))
    (cert : Bool → Prop) (hClosed : Closed (OrbitAgree twoSiteRel) cert) :
    CrossLayerBridgeWitness r H code cert where
  bounded_spec := viableUpToBool_spec r H
  lawvere_obstruction := lawvere_diagonal_no_surjective_truth_pred code
  orbit_split_refuted :=
    (automorphism_invariant_pred_cannot_separate_orbit.{0, 0}
      twoSiteSwap false (fun b => twoSiteHiddenCount b = 1)).orbit_split_refutes_closed_cert
      rfl (fun h => Nat.noConfusion (Nat.succ.inj h)) cert hClosed

set_option genInjectivity false in
/-- **§12 Logical Calibration Closure Witness (`LogicalCalibrationClosureWitness`, `Gate 3b`-compliant):**
Unites fixed-domain `Nat` separation models, unbounded `LPO`/`LPO2`/`MP2` settling equivalences,
arbitrary-`C` `FreeTailRule` / ultrafilter tail characterizations, and `验 ⊭` / `独 ⊭` boundaries. -/
structure LogicalCalibrationClosureWitness (H : Nat) : Prop where
  separations : SeparationModelsWitness
  unbounded_and_tails : UnboundedSettlingAndFiltersWitness
  settling_model_world_wall : UnboundedSettlingModelWorldWitness H
  seven_pillar_evaluative_wall :
    ¬ (∀ d' v', model_all_holds.dynLaw d' v' → model_all_holds.normTarget v')

/-- **Master §12 Logical Calibration Closure Synthesis (`logical_calibration_closure_synthesis`, `0` axioms):**
Closes the formal commitments of `08-METHOD.md` §12 inside pure `Init` with zero axioms. -/
theorem logical_calibration_closure_synthesis (H : Nat) :
    LogicalCalibrationClosureWitness H where
  separations := constructive_separation_models_synthesis
  unbounded_and_tails := unbounded_settling_and_filters_synthesis
  settling_model_world_wall := unbounded_settling_model_world_boundary H
  seven_pillar_evaluative_wall := pillar7_cannot_entail_normative model_all_holds_p7

set_option genInjectivity false in
/-- **Complete Metamathematical & Formal Closeout Witness (`MetamathematicalFormalClosureWitness`,
`Gate 3b`-compliant):**
Joins all `MMB1`, `MMB2`, `I67`, and `MMB3` pure-`Init` witnesses (`0` axioms): seven-pillar
independence, oracle phase boundary, dense rest, finite-domain & separation models, unbounded
settling & ultrafilter tails, infinite-sentence Kleene revision, mutual interpretation of
`CorpusRelFrag`/`TypedFinVal`, and fixed-benchmark expressive minimality. -/
structure MetamathematicalFormalClosureWitness (H : Nat) : Prop where
  master_basis : MetamathematicalBasisMasterWitness
  logical_calibration : LogicalCalibrationClosureWitness H
  infinite_revision : InfiniteSentenceRevisionWitness
  expressive_minimality : ExpressiveMinimalityAndFragmentWitness
  gold_angluin : GoldAngluinIdentification.GoldAngluinWitness
  commoner_liveness : FreeChoicePetriLiveness.CommonerLivenessWitness

/-- **Final Formalization Closeout Synthesis (`metamathematical_formal_closure_synthesis`, `0` axioms):**
Unites every pure-`Init` `0`-axiom module of `#138 MetamathematicalMinimalBasis` into one
verified synthesis witness. -/
theorem metamathematical_formal_closure_synthesis (H : Nat) :
    MetamathematicalFormalClosureWitness H where
  master_basis := metamathematical_basis_master_synthesis
  logical_calibration := logical_calibration_closure_synthesis H
  infinite_revision := infinite_sentence_revision_synthesis
  expressive_minimality := expressive_minimality_and_fragment_synthesis
  gold_angluin := GoldAngluinIdentification.gold_angluin_synthesis
  commoner_liveness := FreeChoicePetriLiveness.commoner_liveness_synthesis

end MetamathematicalMinimalBasis
