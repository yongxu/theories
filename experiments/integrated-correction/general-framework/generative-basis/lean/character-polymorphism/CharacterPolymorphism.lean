import CharacterPolymorphism.Core
import CharacterPolymorphism.InformationBounds

/-!
# Character Polymorphism: Formal Laws & Failure Boundaries (`CharacterPolymorphism`)

Root module synthesizing the substrate-universal laws of character polysemy and polymorphism
across Stratum 1 (`CharacterPolymorphism.Core` — `0`-axiom `Init` + `Becoming.*` +
`GenerativeViability.Core`; `CharacterPolymorphism.InformationBounds` — Mathlib +
`ProbabilityCore.RelativeEntropyDPI` with standard axioms `[propext, Classical.choice, Quot.sound]`
only).

## What Is Proved
1. **Law 1 (Contextual Side-Information Decoding & Slepian–Wolf Rate):**
   - Exact summary join to `Becoming.Kernel.Modal.exactSummary_iff_fibers`
     (`exactSummary_sense_join`), executable finite-inventory biconditional
     (`decodeList_exact_iff_fiber_disjoint`), confusability graph coloring and clique lower bound
     via `Becoming.Kernel.FiniteCounting.card_lower_bound_of_pairwise_sep`
     (`confusability_coloring_iff_disjoint`, `confusable_clique_inventory_lower_bound`).
   - Probabilistic Slepian–Wolf bounds via `ProbabilityCore.klDiv_nonneg` and
     `ProbabilityCore.RelativeEntropyDPI.divergence_push_le`: `condEntropy_nonneg`,
     `condEntropy_le_marginal`, `condEntropy_given_char_le`, `mutualInfo_char_le_sense`,
     `slepian_wolf_zero_rate_iff_fiber_disjoint`, `slepian_wolf_fiber_rate_bound`.
2. **Law 2 (True Polymorphism vs Accidental Homonymy & Pareto Sweet Spot):**
   - Orthogonal `Operator × Domain` factorization with strict `O(k) → O(1)` description-length
     saving (`poly_compression_strict_saving`), sound cross-domain operator transfer
     (`operator_transfer_sound`), orthogonal product entropy additivity and zero residual entropy
     (`orthogonal_factorization_entropy_additivity`), and the Pareto sweet-spot sandwich directly
     calling `GenerativeViability.boundary_sweet_spot_sandwich`
     (`polysemy_pareto_sweet_spot_sandwich`, `polysemy_sweet_spot_witness`).
3. **Failure Boundaries & Firewalls 1 and 2:**
   - Fiber collision impossibility and strictly positive residual conditional entropy
     (`collision_refutes_deterministic_decoder`, `collision_refutes_closed_cert` via
     `Becoming.Kernel.Modal.agree_refutes_closed_cert`, `collision_implies_pos_condEntropy`,
     `binary_collision_pos_entropy_witness`).
   - Context under-determination and Firewall 1 non-certification from finite passing context
     prefixes (`context_underdetermination_breaks_decoding`,
     `context_underdetermination_firewall1_join` via
     `Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise`).
   - Accidental homonym false isomorphism / mis-transfer (`false_isomorphism_breaks_transfer`,
     `accidental_homonym_decodable_yet_breaks_transfer`), Firewall 2 normative non-entailment
     (`lexical_law_not_entails_normative_target`,
     `polysemy_firewall2_not_entails_evaluative_order`), and controlled high-dimensional
     superposition vs destructive collision (`controlled_superposition_vs_accidental_collision_separation`).

## Scope, Empirical Correspondence & Rule 2 Limitations (What Is NOT Proved)
- **What is not proved here (Rule 2 correspondence wall):** These theorems hold for any discrete
  system meeting their explicit premises; they do NOT establish empirically that any specific
  Chinese corpus, classical treatise, or neural representation satisfies fiber-context
  disjointness, exact `Operator × Domain` independence, or distributional stationarity.
- **Zero-hit and finite-prefix walls:** Zero observed collisions in a finite sample never certify
  eternal collision-freedom (Firewall 1), and zero occurrences of a glyph/sense in a finite corpus
  represent `unmapped_yet` unknowns rather than absence of law.
- **Evaluative independence wall (Firewall 2):** Purely lexical, distributional, or
  information-theoretic regularities never entail Stratum-3 normative commitments.
-/

namespace CharacterPolymorphism

open CharacterPolymorphism.Core
open CharacterPolymorphism.InformationBounds

/-- Structured synthesis record combining Law 1, Law 2, and Failure Boundaries into one
checkable certificate without a flat tuple conjunction. -/
structure MasterSynthesisWitness where
  sweetSpot : SweetSpotWitnessSummary
  compressionSaving : ∀ k opCost domCost : Nat,
    2 ≤ k → 0 < opCost → polyDescLen opCost domCost < homonymDescLen k opCost domCost
  homonymSeparation :
    FiberContextDisjoint accidentalHomonymTable.encode accidentalHomonymValid ∧
    ¬ ∃ D : Bool → Bool → Option (OpDomSense Bool Bool),
        RespectsTransfer accidentalHomonymTable.encode D
  binaryCollisionRate :
    condEntropyGivenChar (Finset.univ : Finset Bool) ({()} : Finset Unit)
      (fun _ : Bool => ()) (fun _ : Bool × Unit => (1 / 2 : ℝ)) = Real.log 2 ∧
    0 < condEntropyGivenChar (Finset.univ : Finset Bool) ({()} : Finset Unit)
      (fun _ : Bool => ()) (fun _ : Bool × Unit => (1 / 2 : ℝ))
  firewall2NonEntailment :
    LexicalDisjointLaw polysemyLexicalWitness ∧
    ¬ (∀ (d : LexicalEncodingDynamics (OpDomSense Bool Bool) Bool Bool)
         (ord : Becoming.EvaluativeIndependence.TwoPartyProfile →
                Becoming.EvaluativeIndependence.TwoPartyProfile → Prop),
        LexicalDisjointLaw d →
        Becoming.EvaluativeIndependence.StrictOrder ord →
        Becoming.EvaluativeIndependence.StrictParetoMonotone ord →
        ∀ a b,
          Becoming.EvaluativeIndependence.BothSupported b →
          ¬ Becoming.EvaluativeIndependence.BothSupported a →
          ord b a)
  superpositionGap :
    classicalSuperpositionModel.collisionUtility false true false <
      classicalSuperpositionModel.jointSuperposedUtility false true true

/-- **Master Synthesis (`character_polymorphism_master_synthesis`):**
Joins Law 1 (zero-rate contextual decoding & binary collision entropy wall), Law 2 (strict
`O(k) → O(1)` compression, Pareto sweet-spot witness `1 < 2 < 4`, and orthogonal additivity),
and the Failure Boundaries (accidental homonym mis-transfer, Firewall 2 evaluative independence,
and controlled high-dimensional superposition vs destructive collision) in one verified theorem. -/
theorem character_polymorphism_master_synthesis :
    MasterSynthesisWitness ∧
    (∀ (M S C : Type) [DecidableEq S] (MS : Finset M) (CS : Finset C)
       (q : M → S) (p : M × C → ℝ),
      ProbabilityCore.DonskerVaradhan.IsSimplexDist (MS ×ˢ CS) p →
      condEntropyGivenChar MS CS q p ≤ Real.log (maxFiberCard MS CS q p : ℝ) ∧
      (condEntropyGivenChar MS CS q p = 0 ↔
        FiberContextDisjoint q (fun m c => m ∈ MS ∧ c ∈ CS ∧ 0 < p (m, c)))) ∧
    (∀ (Op Dom : Type) [DecidableEq Op] [DecidableEq Dom]
       (OS : Finset Op) (DS : Finset Dom) (pO : Op → ℝ) (pD : Dom → ℝ),
      ProbabilityCore.DonskerVaradhan.IsSimplexDist OS pO →
      ProbabilityCore.DonskerVaradhan.IsSimplexDist DS pD →
      shannonEntropy (OS ×ˢ DS) (fun od => pO od.1 * pD od.2) =
        shannonEntropy OS pO + shannonEntropy DS pD) := by
  have hSweet : SweetSpotWitnessSummary := polysemy_sweet_spot_witness
  have hHom := accidental_homonym_decodable_yet_breaks_transfer
  obtain ⟨_, hBinEq, hBinPos⟩ := binary_collision_pos_entropy_witness
  have hFw2 := polysemy_firewall2_not_entails_evaluative_order
  obtain ⟨_, _, hSupGap, _⟩ := controlled_superposition_vs_accidental_collision_separation
  refine ⟨{
      sweetSpot := hSweet
      compressionSaving := poly_compression_strict_saving
      homonymSeparation := hHom
      binaryCollisionRate := ⟨hBinEq, hBinPos⟩
      firewall2NonEntailment := hFw2
      superpositionGap := hSupGap
    }, ?_, ?_⟩
  · intro M S C _ MS CS q p hp
    exact ⟨(slepian_wolf_fiber_rate_bound MS CS q p hp).1,
      slepian_wolf_zero_rate_iff_core_fiber_disjoint MS CS q p hp⟩
  · intro Op Dom _ _ OS DS pO pD hO hD
    obtain ⟨hAdd, _, _⟩ := orthogonal_factorization_entropy_additivity OS DS pO pD hO hD
    exact hAdd

end CharacterPolymorphism
