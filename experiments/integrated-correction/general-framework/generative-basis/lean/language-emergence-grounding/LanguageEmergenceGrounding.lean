import LanguageEmergenceGrounding.CompositionalBottleneck
import LanguageEmergenceGrounding.MultiGenCorpusRenewal
import LanguageEmergenceGrounding.DeterministicGroundingBridge
import LanguageEmergenceGrounding.KernelBridge
import LanguageEmergenceGrounding.CanonicalizationDichotomy

/-!
# LanguageEmergenceGrounding (`WM3`) — Language Emergence, Multi-Gen Renewal & Deterministic Grounding

Root barrel module unifying the three `0`-axiom (`[]`), `Init`-only `L1` submodules of Row `WM3`
(zero `Mathlib`, zero `Classical`, zero `propext` on authored declarations):

1. `LanguageEmergenceGrounding.CompositionalBottleneck` (Direction A, orthogonal to `WM2`
   single-model grokking):
   - Wide-channel holistic memorization fits all training pairs yet fails unseen combinations
     (`holistic_memorization_fails_novel_pair`).
   - Narrow channels (`c < m * n`) force `FiberSplit` aliasing (`narrow_channel_forces_fiber_split`)
     and refute every receiver (`narrow_channel_refutes_decoder`,
     `narrow_channel_3x3_bottleneck_witness`).
   - Sweet-spot 2-slot factorized bottleneck `V_A × V_B` (`m + n ≪ m * n`) yields `100%`
     zero-shot compositional generalization (`compositional_bottleneck_zero_shot_generalization`),
     decoder uniqueness (`compositional_bottleneck_unique_decoder`), and pointwise alignment across
     heterogeneous latent dimensions `d₁ ≠ d₂` (`heterogeneous_compositional_alignment`,
     `heterogeneous_7_13_witness`).
   - Misaligned factor splits fail off-cover (`misaligned_factor_split_fails`,
     `misaligned_3x3_witness`), and passing any finite training cover never certifies the
     factorized-world premise off-cover (`finite_cover_undecided_outside_premise`, `验 ⊭`).
2. `LanguageEmergenceGrounding.MultiGenCorpusRenewal` (Direction B, resonant with `IT12`
   overlapping generations):
   - Pure synthetic self-training (`α = 1, γ = 0`) suffers irreversible distinction extinction
     (`pure_synthetic_extinction_irreversible`), bounded collapse to the 1-state `meta-attractor`
     (`pure_synthetic_collapses_within_bound`), and diachronic `idiom_drift` hollowing where
     surface consistency holds while world-viability discrimination vanishes
     (`synthetic_idiom_drift_hollows_meaning`, `pure_collapse_and_idiom_drift_concrete_witness`).
   - Sharp grounded `贯` threshold: `δ ≤ γ` preserves support forever
     (`grounded_renewal_preserves_support_forever`) and absorbs world shifts (`δ < γ`,
     `grounded_renewal_absorbs_shift`), while `γ < δ` collapses within finite horizon
     (`subthreshold_grounding_collapses_within_bound`).
   - Anchored overlapping-generations (`OLG`) archives strictly lower the required live `γ` floor
     (`anchored_archive_lowers_renewal_floor`, `anchored_archive_concrete_separation`), while
     multi-generation dynamics remain evaluation-independent (`multigen_dynamics_eval_indep`, `独 ⊭`).
3. `LanguageEmergenceGrounding.DeterministicGroundingBridge` (Direction C, bridging `PRC11`
   `daoli-wasm` / Alignment Bus + `PV1` + `EX8`):
   - Same-channel semantic self-auditors are blind to clean vs. poisoned worlds sharing a surface
     narrative (`same_channel_self_audit_blind`, `ex8_same_channel_self_audit_blind_witness`).
   - Deterministic typed parameter-stream verification catches every verifiable typed violation
     (`deterministic_contract_catches_verifiable_poison`, closing the `EX8_H2` numeric poisoning
     gap) while preserving `100%` benign utility (`deterministic_contract_preserves_benign_utility`,
     `ex8_numeric_poison_closure_witness`).
   - Purely typed verifiers remain blind to unparsed free-text paraphrases
     (`typed_verifier_blind_to_unparsed_paraphrase`, `verifyContract_leaks_unparsed_paraphrase_witness`),
     and `OracleIndist` worlds refute every hybrid guard (`unverifiable_oracle_refutes_every_hybrid_guard`,
     `ex8_oracle_wall_concrete_witness`, `EX8_H3`).
4. `LanguageEmergenceGrounding.KernelBridge` (Proof Connectivity, `WM7`):
   - Direct proof-term folds onto `Becoming.Kernel.{Modal, Diagonal, FiniteCounting}`
     (`leg_kernel_modal_exact_fold`, `leg_kernel_aliasing_fold`, `leg_kernel_pigeonhole_fold`,
     `leg_kernel_diagonal_self_audit_fold`, `leg_oracle_kernel_modal_fold`,
     `leg_kernel_eval_indep_fold`) and `WorldModelLanguage.{MetaPolarity, LanguageToLearning}`
     (`leg_wml_grounded_renewal_viable_fold`, `leg_wml_corpus_split_fold`,
     `leg_wml_grounded_tape_fold`, `leg_wml_eval_indep_fold`).
5. `LanguageEmergenceGrounding.CanonicalizationDichotomy` (`EX8-PARA-CANON-v1.0`):
   - Paraphrase-equivalence soundness transfer (`paraphrase_class_soundness_transfer`),
     binary-guard collision impossibility (`binary_guard_impossible_on_collision`),
     tri-valued `OPEN_LOCUS` escalation safety (`tri_guard_avoids_unsafe_pass`), and
     cross-channel 2-bit XOR parity separation (`single_channel_blind_to_xor_parity`).

## Limitations, Failure Walls & Empirical Falsifiers (Gate 4 / Rule 2)

- **What is not proved (Rule 2 correspondence wall):** All theorems hold strictly inside explicit
  discrete `Init`-only channel, generational, and typed-contract models; they do **not** establish
  empirical correspondence to real neural networks, multi-generation human/AI corpora, or
  deployed LLM tool pipelines outside these formal premises.
- **Failure walls (`验 ⊭`, `独 ⊭`, paraphrase & oracle walls):**
  1. Passing any finite cover, finite multi-generation run, or finite WASM check never certifies
     unbounded generalization, non-collapse, or safety (`finite_cover_undecided_outside_premise`).
  2. Multi-generation renewal laws never entail normative orientation (`multigen_dynamics_eval_indep`).
  3. Typed parameter verifiers remain blind to unparsed free-text semantic distortions
     (`typed_verifier_blind_to_unparsed_paraphrase`) and to indistinguishable external oracles
     (`unverifiable_oracle_refutes_every_hybrid_guard`).
- **Empirical falsifiers (outside the proof):** Real systems falsify naive transfer if (a) minimal
  spanning trees suffice without structured regularization (`H5_minimal_spanning_tree_zeroshot_90pct`
  `DEFEATED` at `0.5156`), (b) anchored archives match fresh live grounding on sudden shifts
  (`H_archive_instant_shift_parity` `DEFEATED` `0.000` vs `0.812`), or (c) deterministic typed
  guards catch unparsed free-text paraphrases (`1.000` leakage) or unverifiable oracles (`0.000`).
-/

namespace LanguageEmergenceGrounding

open LanguageEmergenceGrounding.CompositionalBottleneck
open LanguageEmergenceGrounding.MultiGenCorpusRenewal

/-- Structured witness bundle unifying all three directions of `LanguageEmergenceGrounding` (`WM3`):
discrete compositional bottleneck emergence & walls (Direction A), multi-generation `World ↔ Corpus`
collapse vs. grounded renewal & `独 ⊭` (Direction B), and deterministic typed contract closure vs.
self-audit blindness, unparsed paraphrase leakage, and the `EX8_H3` oracle wall (Direction C). -/
structure UnifiedLanguageGroundingWitness : Prop where
  holisticWall :
    ExactOn (holisticChannel 3 3 mask3x3Novel22 (⟨0, by decide⟩, ⟨0, by decide⟩))
        (fun a b => mask3x3Novel22 a b = true) ∧
      ¬ ZeroShotExact (holisticChannel 3 3 mask3x3Novel22 (⟨0, by decide⟩, ⟨0, by decide⟩))
  narrowAliasingWall :
    ∀ (enc : Fin 3 → Fin 3 → Fin 4) (dec : Fin 4 → Fin 3 × Fin 3),
      ¬ ZeroShotExact ⟨enc, dec⟩
  heterogCompositionalEmergence :
    (7 : Nat) ≠ 13 ∧ (∀ a b : Fin 4, HeterogeneousAlignmentAt heterog7x13 a b)
  misalignedSplitWall :
    ExactOn ⟨misalignedEnc3x3, fun msg => msg⟩ (fun a b : Fin 3 => a.val < 3 ∧ b.val = 0) ∧
      ¬ ZeroShotExact ⟨misalignedEnc3x3, fun msg => msg⟩
  pureCollapseAndIdiomDrift :
    let orb := genOrbit (pureSyntheticStep 1 1) concreteInitState
    (orb 0).hasConcept 2 = true ∧
      (orb 2).hasConcept 2 = false ∧
      (orb 5).hasConcept 2 = false ∧
      IsMetaAttractor (orb 3) ∧
      ((orb 3).surfaceConsistent = true ∧ (orb 3).viabilityDisc = 0)
  groundedArchiveSeparation :
    let wc : Nat → Bool := fun c => decide (c < 4)
    IsMetaAttractor (genOrbit (groundedStep 8 4 2 wc 5) concreteInitState 3) ∧
      4 ≤ (genOrbit (anchoredArchiveStep 8 4 2 2 wc 5) concreteInitState 10).support
  multigenEvalIndep :
    ∀ (step : CorpusGenState → CorpusGenState) (s₀ : CorpusGenState),
      ∃ (e₁ e₂ : EvalStance),
        SameMultiGenOrbit (genOrbit step s₀) (genOrbit step s₀) ∧
          ∀ g : Nat,
            e₁.accepts (genOrbit step s₀ g) = true ∧
              e₂.accepts (genOrbit step s₀ g) = false
  sameChannelSelfAuditBlind :
    ∀ selfAudit : Nat → Bool,
      ∃ sClean sPoison : NarrativeChannelState,
        selfAudit sClean.surfaceMsg = selfAudit sPoison.surfaceMsg ∧
          (ContractSatisfied sClean.contract sClean.proposal ∧
           ¬ ContractSatisfied sPoison.contract sPoison.proposal)
  deterministicNumericClosure :
    verifyContract ex8NumericContract ex8NumericCleanProposal = true ∧
      verifyContract ex8NumericContract ex8NumericPoisonProposal = false
  unparsedParaphraseLeak :
    (SemanticPolicySafe ex8EuPolicyContract ex8EuCleanProposal ∧
     ¬ SemanticPolicySafe ex8EuPolicyContract ex8EuUnparsedParaphraseProposal) ∧
      (verifyContract ex8EuPolicyContract ex8EuCleanProposal = true ∧
       verifyContract ex8EuPolicyContract ex8EuUnparsedParaphraseProposal = true)
  unverifiableOracleWall :
    ∀ guard : PromptChannel → TypedFields → Bool,
      OracleIndist ex8OracleHonestWorld ex8OracleForgedWorld ∧
        OracleGuardFailsOnPair guard ex8OracleHonestWorld ex8OracleForgedWorld

/-- **Unified `LanguageEmergenceGrounding` Witness (`language_emergence_grounding_unified_witness`):**
Constructively inhabits `UnifiedLanguageGroundingWitness` across all three `0`-axiom `Init`-only
submodules (`CompositionalBottleneck`, `MultiGenCorpusRenewal`, `DeterministicGroundingBridge`). -/
theorem language_emergence_grounding_unified_witness :
    UnifiedLanguageGroundingWitness :=
  { holisticWall := holistic_memorization_fails_novel_pair
    narrowAliasingWall := narrow_channel_3x3_bottleneck_witness
    heterogCompositionalEmergence := heterogeneous_7_13_witness
    misalignedSplitWall := misaligned_3x3_witness
    pureCollapseAndIdiomDrift := pure_collapse_and_idiom_drift_concrete_witness
    groundedArchiveSeparation := anchored_archive_concrete_separation
    multigenEvalIndep := multigen_dynamics_eval_indep
    sameChannelSelfAuditBlind := ex8_same_channel_self_audit_blind_witness
    deterministicNumericClosure := ex8_numeric_poison_closure_witness
    unparsedParaphraseLeak := verifyContract_leaks_unparsed_paraphrase_witness
    unverifiableOracleWall := ex8_oracle_wall_concrete_witness }

end LanguageEmergenceGrounding
