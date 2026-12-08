#!/usr/bin/env python3
"""Hardened `-B -O`-safe verifier for `MetamathematicalMinimalBasis` (`Rows MMB1, MMB2, I67 & MMB3`: 8 L1 0-axiom submodules + root).

Zero bare `assert` statements; every invariant uses `require(...)`.
Audits:
1. Stateful lexical comment, string, & char-literal stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`, `'...'`).
2. Forbidden-token & multi-line import scanner for `100%` pure `Init`-only `0`-axiom modules:
   forbids `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`,
   `skipKernelTC`, `opaque`, `partial`, `lemma`, `private`, `class`, `instance`, `#eval`, `#reduce`,
   `#exit`, `set_option warningAsError/linter.*`, `have/let _ :=`, `run_cmd`/`elab`/`macro`/`initialize`,
   `funext`, `by_cases`, `Classical.*`, `Mathlib`/`UniversalKernel`/`QuantumOperatorLayer`, and all
   `KD1`-refactored `Becoming.*` modules (`DeadlineCore`, `NoReturnAt`, `Amounts`, `Stock`,
   `GrammarLaws`, `Laws`, `CatalyticOpenComposition`, `CatalyticDiagonal`, `Viability`, `Gluing`).
3. Anti-drift Gate 2/3a/3b/3c/4 compliance, `MARKET_WORDS` identifier hygiene, and Python `-B -O`
   hygiene (zero bare `assert`, zero home-directory path leaks).
4. Unmodified `.olean` compilation under `leanprover/lean4:v4.30.0-rc2` (`-DwarningAsError=true`,
   0 errors, 0 warnings) using strict single-threaded env (`LEAN_NUM_THREADS=1`,
   `BECOMING_LEAN_THREADS=1`, `BECOMING_LEAN_SLOTS=1`, `BECOMING_JOBS=1`, `PYTHONDONTWRITEBYTECODE=1`)
   via direct `lean` invocation over the tiny `Init`-only L1 prerequisite closure (no `lake` Mathlib fetch).
5. Full Lean kernel `Environment` audit via `Lean.collectAxioms`, `env.getModuleIdxFor?`,
   transitive `env.header.moduleData` DFS traversal, `Lean.isExtern`, `Lean.Compiler.getImplementedBy?`,
   `isUnsafe`, `lambdaTelescope` unused-Prop-premise check on authored theorems, and non-source-ranged
   compiler-helper checks (`allowed_authored = []`, `allowed_compiler = []`).
6. Supports `--with-tampers` (default on unless `--skip-tampers`), `--static-only` (`EXACT_LEAN=0`),
   and `--check-only` without overwriting `utc`.

Limitations & Failure Walls: static scans and kernel-axiom checks verify formal syntactic/kernel
compliance only and never establish empirical model correspondence (Rule 2), eternal safety from
finite passing prefixes (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`), absolute minimality outside
`KernelPillarModel`, or normative choices (`独 ⊭`).
"""
from __future__ import annotations

import argparse
import ast
import contextlib
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
REPO_ROOT = LEAN_ROOT.parents[4]
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
PACKAGE = "MetamathematicalMinimalBasis"
RECEIPT_FILE = HERE / "metamathematical-minimal-basis-verification.json"

CORE_FORBIDDEN_IMPORTS = ("Mathlib", "QuantumOperatorLayer", "UniversalKernel")
KD1_FORBIDDEN_IMPORTS = (
    "Becoming.DeadlineCore",
    "Becoming.NoReturnAt",
    "Becoming.Amounts",
    "Becoming.Stock",
    "Becoming.GrammarLaws",
    "Becoming.Laws",
    "Becoming.CatalyticOpenComposition",
    "Becoming.CatalyticDiagonal",
    "Becoming.Viability",
    "Becoming.Gluing",
)
ALL_FORBIDDEN_IMPORTS = CORE_FORBIDDEN_IMPORTS + KD1_FORBIDDEN_IMPORTS

ALLOWED_DIRECT_IMPORTS: dict[str, frozenset[str]] = {
    f"{PACKAGE}.KernelMinimalIndependence": frozenset({
        "Init",
        "Becoming.Kernel.Modal",
        "Becoming.Kernel.Diagonal",
        "Becoming.FinitePrefixFirewall",
    }),
    f"{PACKAGE}.ConstructiveOracleCalibration": frozenset({
        "Init",
    }),
    f"{PACKAGE}.RelationalExpressibilityLimits": frozenset({
        "Becoming.Kernel.Modal",
        "Becoming.Kernel.Diagonal",
        "Becoming.FinitePrefixFirewall",
    }),
    f"{PACKAGE}.DenseRestCalibration": frozenset({
        "Init",
        f"{PACKAGE}.ConstructiveOracleCalibration",
    }),
    f"{PACKAGE}.ConstructiveSeparationModels": frozenset({
        "Init",
        f"{PACKAGE}.ConstructiveOracleCalibration",
    }),
    f"{PACKAGE}.UnboundedSettlingAndFilters": frozenset({
        "Init",
        "Becoming.Kernel.Modal",
        "Becoming.FinitePrefixFirewall",
        f"{PACKAGE}.ConstructiveOracleCalibration",
    }),
    f"{PACKAGE}.InfiniteSentenceRevision": frozenset({
        "Init",
        "Becoming.Kernel.Modal",
        "Becoming.FinitePrefixFirewall",
        f"{PACKAGE}.ConstructiveOracleCalibration",
    }),
    f"{PACKAGE}.ExpressiveMinimalityAndFragment": frozenset({
        "Init",
        "Becoming.Kernel.Modal",
        "Becoming.Kernel.Diagonal",
        "Becoming.FinitePrefixFirewall",
        f"{PACKAGE}.KernelMinimalIndependence",
        f"{PACKAGE}.RelationalExpressibilityLimits",
    }),
    PACKAGE: frozenset({
        "Init",
        "Becoming.Kernel.Modal",
        "Becoming.Kernel.Diagonal",
        "Becoming.FinitePrefixFirewall",
        f"{PACKAGE}.KernelMinimalIndependence",
        f"{PACKAGE}.ConstructiveOracleCalibration",
        f"{PACKAGE}.RelationalExpressibilityLimits",
        f"{PACKAGE}.DenseRestCalibration",
        f"{PACKAGE}.ConstructiveSeparationModels",
        f"{PACKAGE}.UnboundedSettlingAndFilters",
        f"{PACKAGE}.InfiniteSentenceRevision",
        f"{PACKAGE}.ExpressiveMinimalityAndFragment",
        f"{PACKAGE}.GoldAngluinIdentification",
        f"{PACKAGE}.FreeChoicePetriLiveness",
    }),
    f"{PACKAGE}.GoldAngluinIdentification": frozenset({
        "Init",
        "Becoming.Kernel.Modal",
        "Becoming.FinitePrefixFirewall",
        f"{PACKAGE}.ConstructiveOracleCalibration",
        f"{PACKAGE}.ConstructiveSeparationModels",
    }),
    f"{PACKAGE}.FreeChoicePetriLiveness": frozenset({
        "Init",
        "Becoming.Kernel.Modal",
        "Becoming.FinitePrefixFirewall",
        f"{PACKAGE}.ConstructiveOracleCalibration",
    }),
}

L1_PREREQ_SOURCES: dict[str, Path] = {
    "GenerativeCore": LEAN_ROOT / "GenerativeCore.lean",
    "Becoming.Kernel.Modal": LEAN_ROOT / "becoming/Becoming/Kernel/Modal.lean",
    "Becoming.Kernel.Diagonal": LEAN_ROOT / "becoming/Becoming/Kernel/Diagonal.lean",
    "Becoming.FinitePrefixFirewall": LEAN_ROOT / "becoming/Becoming/FinitePrefixFirewall.lean",
}

FORBIDDEN_TOKENS = (
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bunsafe\b",
    r"@\s*\[[^\]]*\bimplemented_by\b",
    r"@\s*\[[^\]]*\bextern\b",
    r"\bnative_decide\b",
    r"skipKernelTC",
    r"\bopaque\b",
    r"\bpartial\b",
    r"\blemma\b",
    r"\bprivate\b",
    r"\bclass\b",
    r"\binstance\b",
    r"\bset_option\s+(?:warningAsError|linter\.)",
    r"\b(?:have|let)\s+_\s*:=",
    r"#\s*(?:eval|reduce|exit)\b",
    r"\b(?:run_cmd|elab|macro|initialize)\b",
    r"\bfunext\b",
    r"\bby_cases\b",
    r"\bClassical\.",
)

PATH_LEAK = "/" + "Users" + "/"

MARKET_WORDS = frozenset({
    "cost", "costs", "costly", "costing",
    "charge", "charges", "charged", "charging",
    "budget", "budgets", "budgeted",
    "pay", "pays", "paying", "payment", "payments", "paid",
    "price", "prices", "priced", "pricing",
    "spend", "spends", "spending", "spent",
    "accounting",
    "credit", "credits", "credited", "crediting",
    "fee", "fees",
    "profit", "profits", "profitable",
    "fund", "funds", "funded", "funding",
})

CHAR_LITERAL = re.compile(r"(?<![\w'])'(?:[^'\\\n]|\\(?:x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|[^\n]))'")

SCOPE = (
    "Formal Theory (`理 ⊢`) Lean 4 verification for `Rows MMB1, MMB2, I67 & MMB3` (`MetamathematicalMinimalBasis`) "
    "(`KernelMinimalIndependence`, `ConstructiveOracleCalibration`, `DenseRestCalibration`, "
    "`RelationalExpressibilityLimits`, `ConstructiveSeparationModels`, `UnboundedSettlingAndFilters`, "
    "`InfiniteSentenceRevision`, `ExpressiveMinimalityAndFragment`, `GoldAngluinIdentification`, "
    "`FreeChoicePetriLiveness`) plus root barrel "
    "(`MetamathematicalMinimalBasis.lean`), importing only `Init` and `KD1`-disjoint invariant core "
    "modules (`Becoming.Kernel.Modal`, `Becoming.Kernel.Diagonal`, `Becoming.FinitePrefixFirewall`). "
    "Establishes strict pairwise logical independence of the seven mother-basis pillars inside "
    "`KernelPillarModel`, fixed-benchmark expressive minimality and benchmark-relativity meta-boundary, "
    "exact constructive `LPO`/`WLPO`/`LLPO`/`MP` reverse-mathematics calibrations "
    "for unbounded viability and finite-horizon decidability, constructive dense-halving refutation "
    "and `LPO`-calibrated rest vs. endless fall (`DenseRestCalibration`), fixed-domain `Nat` Kripke (`K2Nat`) and "
    "topological sheaf (`NInf`/`WedgeNInf`) separations plus continuous-modulus and diagonal obstructions, "
    "list-free bounded/unbounded settling (`LPO`/`LPO2`/`MP2`), arbitrary-`C` `FreeTailRule`/ultrafilter "
    "tail laws, infinite-sentence Kleene revision (`omega_limit_is_least_fixed`, `infChain_never_settles_finitely`, "
    "`exact_k_undecided_fixed_point`, `infLiarChain_every_fixed_leaves_infinitely_many_undecided`, `LPO`/`WLPO` calibration), "
    "automorphism-invariance blindness, Lawvere/Tarski diagonal undefinability, "
    "mutual interpretation between `CorpusRelFrag` and `TypedFinVal` across all finite scales with the Cantor "
    "no-internal-unbounded-power obstruction, united in `MetamathematicalFormalClosureWitness` "
    "and `MetamathematicalBasisMasterWitness` with explicit `验 ⊭` (`FinitePrefixFirewall`) and `独 ⊭` (`ParamIndep`) walls. "
    "Limitations and failure walls: theorems hold inside explicit finite, topological, and computable `Init` models "
    "and never establish empirical correspondence (Rule 2); finite passing logs never certify eternal "
    "viability or global infinite-sentence stabilization (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`), unbounded dichotomies require unprovable "
    "`LPO`/`LPO2`/`WLPO`/`MP2` oracles or non-principal ultrafilters, minimality is relative to a declared resource benchmark "
    "rather than benchmark-free, full higher-order Lean dependent type theory / internal powerset lies outside first-order "
    "relational carriers, full `HA^ω` Lifschitz-realizability metatheory remains external, and pure "
    "dynamical laws never entail normative selections (`独 ⊭`)."
)

COMPILER_SUFFIXES = (
    ".mk.injEq",
    ".injEq",
    ".inj",
    ".noConfusion",
    ".noConfusionType",
    ".casesOn",
    ".recOn",
    ".rec",
    ".ctorIdx",
    ".toCtorIdx",
    ".sizeOf_spec",
    ".below",
    ".brecOn",
    ".binductionOn",
    ".eq_1",
    ".eq_2",
    ".eq_3",
    ".eq_4",
    ".eq_5",
    ".eq_6",
    ".eq_7",
    ".eq_8",
    ".eq_def",
)
INTERNAL_SPLITTER_MARKERS = ("._match_", ".match_", "._proof_", "._simp_", ".eq_def", ".eq_")

MODULE_SPECS = [
    {
        "mod": f"{PACKAGE}.KernelMinimalIndependence",
        "rel": "metamathematical-minimal-basis/MetamathematicalMinimalBasis/KernelMinimalIndependence.lean",
        "expected": frozenset({
            f"{PACKAGE}.KernelMinimalIndependence.cycle_gluing_iff_even",
            f"{PACKAGE}.KernelMinimalIndependence.pillar4_iff_even_cycle",
            f"{PACKAGE}.KernelMinimalIndependence.pillar5_never_returns",
            f"{PACKAGE}.KernelMinimalIndependence.pillar6_refutes_sound_monitor",
            f"{PACKAGE}.KernelMinimalIndependence.pillar7_cannot_entail_normative",
            f"{PACKAGE}.KernelMinimalIndependence.model_all_holds_satisfies_all",
            f"{PACKAGE}.KernelMinimalIndependence.model_missing_P1_witness",
            f"{PACKAGE}.KernelMinimalIndependence.model_missing_P2_witness",
            f"{PACKAGE}.KernelMinimalIndependence.model_missing_P3_witness",
            f"{PACKAGE}.KernelMinimalIndependence.model_missing_P4_witness",
            f"{PACKAGE}.KernelMinimalIndependence.model_missing_P5_witness",
            f"{PACKAGE}.KernelMinimalIndependence.model_missing_P6_witness",
            f"{PACKAGE}.KernelMinimalIndependence.model_missing_P7_witness",
            f"{PACKAGE}.KernelMinimalIndependence.kernel_seven_pillars_strictly_independent",
        }),
    },
    {
        "mod": f"{PACKAGE}.ConstructiveOracleCalibration",
        "rel": "metamathematical-minimal-basis/MetamathematicalMinimalBasis/ConstructiveOracleCalibration.lean",
        "expected": frozenset({
            f"{PACKAGE}.ConstructiveOracleCalibration.lpo_implies_wlpo",
            f"{PACKAGE}.ConstructiveOracleCalibration.eternal_viability_dichotomy_iff_lpo",
            f"{PACKAGE}.ConstructiveOracleCalibration.monotone_floor_breach_dichotomy_iff_lpo",
            f"{PACKAGE}.ConstructiveOracleCalibration.non_eternal_refutation_dichotomy_iff_wlpo",
            f"{PACKAGE}.ConstructiveOracleCalibration.monotone_non_eternal_refutation_dichotomy_iff_wlpo",
            f"{PACKAGE}.ConstructiveOracleCalibration.viableUpToBool_spec",
            f"{PACKAGE}.ConstructiveOracleCalibration.bounded_horizon_first_breach_decidable",
            f"{PACKAGE}.ConstructiveOracleCalibration.bounded_horizon_viability_decidable_without_oracle",
            f"{PACKAGE}.ConstructiveOracleCalibration.finite_prefix_cannot_certify_eternal_viability",
            f"{PACKAGE}.ConstructiveOracleCalibration.oracle_phase_boundary_calibration",
        }),
    },
    {
        "mod": f"{PACKAGE}.RelationalExpressibilityLimits",
        "rel": "metamathematical-minimal-basis/MetamathematicalMinimalBasis/RelationalExpressibilityLimits.lean",
        "expected": frozenset({
            f"{PACKAGE}.RelationalExpressibilityLimits.closed_orbitAgree_iff_autoInvariantPred",
            f"{PACKAGE}.RelationalExpressibilityLimits.automorphism_invariant_pred_cannot_separate_orbit",
            f"{PACKAGE}.RelationalExpressibilityLimits.autoInvariant_summary_cannot_decode_orbit_split",
            f"{PACKAGE}.RelationalExpressibilityLimits.relIso_reading_cannot_recover_orbit_split",
            f"{PACKAGE}.RelationalExpressibilityLimits.uncoupled_quantity_unreadable_from_relations",
            f"{PACKAGE}.RelationalExpressibilityLimits.lawvere_diagonal_no_surjective_truth_pred",
            f"{PACKAGE}.RelationalExpressibilityLimits.fixed_relational_syntax_undefinability",
            f"{PACKAGE}.RelationalExpressibilityLimits.propUnfolding_unfolds",
            f"{PACKAGE}.RelationalExpressibilityLimits.propUnfolding_obstruction",
            f"{PACKAGE}.RelationalExpressibilityLimits.swap_automorphism_forbids_pair_formula_separation",
            f"{PACKAGE}.RelationalExpressibilityLimits.symmetric_two_node_cannot_interpret_ordered_pair",
            f"{PACKAGE}.RelationalExpressibilityLimits.anchored_spec_consequences",
            f"{PACKAGE}.RelationalExpressibilityLimits.finite_rel_fragment_pairing_and_bounded_comprehension",
        }),
    },
    {
        "mod": f"{PACKAGE}.DenseRestCalibration",
        "rel": "metamathematical-minimal-basis/MetamathematicalMinimalBasis/DenseRestCalibration.lean",
        "expected": frozenset({
            f"{PACKAGE}.DenseRestCalibration.everyRunRests_implies_noEndlessFall",
            f"{PACKAGE}.DenseRestCalibration.dyadic_has_endless_fall",
            f"{PACKAGE}.DenseRestCalibration.dyadic_not_everyRunRests",
            f"{PACKAGE}.DenseRestCalibration.bool_noEndlessFall",
            f"{PACKAGE}.DenseRestCalibration.everyRunRests_bool_iff_lpo",
            f"{PACKAGE}.DenseRestCalibration.nat_not_not_rests",
            f"{PACKAGE}.DenseRestCalibration.nat_noEndlessFall",
            f"{PACKAGE}.DenseRestCalibration.everyRunRests_nat_iff_lpo",
            f"{PACKAGE}.DenseRestCalibration.dense_rest_calibration_holds",
        }),
    },
    {
        "mod": f"{PACKAGE}.ConstructiveSeparationModels",
        "rel": "metamathematical-minimal-basis/MetamathematicalMinimalBasis/ConstructiveSeparationModels.lean",
        "expected": frozenset({
            f"{PACKAGE}.ConstructiveSeparationModels.mp_iff_mpNotNot",
            f"{PACKAGE}.ConstructiveSeparationModels.lpo_iff_wlpo_and_mp",
            f"{PACKAGE}.ConstructiveSeparationModels.wlpo_implies_llpo",
            f"{PACKAGE}.ConstructiveSeparationModels.lpo_implies_llpo",
            f"{PACKAGE}.ConstructiveSeparationModels.wlpoRule_iff_wlpo_and_choice",
            f"{PACKAGE}.ConstructiveSeparationModels.k2nat_wlpo_of_metaEM",
            f"{PACKAGE}.ConstructiveSeparationModels.k2nat_finSeq_separates_wlpo_from_lpo_and_mp",
            f"{PACKAGE}.ConstructiveSeparationModels.ninf_not_sheafLPO",
            f"{PACKAGE}.ConstructiveSeparationModels.ninf_not_sheafMP",
            f"{PACKAGE}.ConstructiveSeparationModels.ninf_not_sheafMPNotNot",
            f"{PACKAGE}.ConstructiveSeparationModels.ninf_not_unrestricted_sheafWLPO",
            f"{PACKAGE}.ConstructiveSeparationModels.ninf_witness_family_separates_unconditionally",
            f"{PACKAGE}.ConstructiveSeparationModels.wedge_not_sheafWLPO",
            f"{PACKAGE}.ConstructiveSeparationModels.no_continuous_wlpo_decider",
            f"{PACKAGE}.ConstructiveSeparationModels.no_continuous_llpo_selector",
            f"{PACKAGE}.ConstructiveSeparationModels.diagonal_code_refutes_self_decider",
            f"{PACKAGE}.ConstructiveSeparationModels.constructive_separation_models_synthesis",
        }),
    },
    {
        "mod": f"{PACKAGE}.UnboundedSettlingAndFilters",
        "rel": "metamathematical-minimal-basis/MetamathematicalMinimalBasis/UnboundedSettlingAndFilters.lean",
        "expected": frozenset({
            f"{PACKAGE}.UnboundedSettlingAndFilters.bounded_change_arbitrary_settles_iff_lpo",
            f"{PACKAGE}.UnboundedSettlingAndFilters.lpo2_implies_lpo",
            f"{PACKAGE}.UnboundedSettlingAndFilters.acyclic_nat_counter_recurs",
            f"{PACKAGE}.UnboundedSettlingAndFilters.unbounded_settling_dichotomy_iff_lpo2",
            f"{PACKAGE}.UnboundedSettlingAndFilters.unbounded_not_recurs_to_settles_iff_mp2",
            f"{PACKAGE}.UnboundedSettlingAndFilters.changedByNoSingle_iff_cofinite_invariant",
            f"{PACKAGE}.UnboundedSettlingAndFilters.finite_covered_no_nonconstant_tail",
            f"{PACKAGE}.UnboundedSettlingAndFilters.dedekind_infinite_tail_gives_wlpoRule",
            f"{PACKAGE}.UnboundedSettlingAndFilters.nonconstant_tail_exists_iff_freeTailRule",
            f"{PACKAGE}.UnboundedSettlingAndFilters.decidedUltrafilter_tail_no_least_coupling",
            f"{PACKAGE}.UnboundedSettlingAndFilters.unbounded_settling_model_world_boundary",
            f"{PACKAGE}.UnboundedSettlingAndFilters.unbounded_settling_evaluative_boundary",
            f"{PACKAGE}.UnboundedSettlingAndFilters.unbounded_settling_and_filters_synthesis",
        }),
    },
    {
        "mod": f"{PACKAGE}.InfiniteSentenceRevision",
        "rel": "metamathematical-minimal-basis/MetamathematicalMinimalBasis/InfiniteSentenceRevision.lean",
        "expected": frozenset({
            f"{PACKAGE}.InfiniteSentenceRevision.eval3_omega_continuous",
            f"{PACKAGE}.InfiniteSentenceRevision.omega_limit_is_fixed",
            f"{PACKAGE}.InfiniteSentenceRevision.omega_limit_is_least_fixed",
            f"{PACKAGE}.InfiniteSentenceRevision.infChain_never_settles_finitely",
            f"{PACKAGE}.InfiniteSentenceRevision.infChain_omega_limit_least_fixed",
            f"{PACKAGE}.InfiniteSentenceRevision.exact_k_undecided_fixed_point",
            f"{PACKAGE}.InfiniteSentenceRevision.infLiarChain_every_fixed_leaves_infinitely_many_undecided",
            f"{PACKAGE}.InfiniteSentenceRevision.infinite_revision_decided_dichotomy_iff_lpo",
            f"{PACKAGE}.InfiniteSentenceRevision.infinite_revision_undecided_dichotomy_iff_wlpo",
            f"{PACKAGE}.InfiniteSentenceRevision.every_system_has_omega_limit_valuation_implies_lpo",
            f"{PACKAGE}.InfiniteSentenceRevision.infinite_revision_finite_prefix_wall",
            f"{PACKAGE}.InfiniteSentenceRevision.infinite_sentence_revision_synthesis",
        }),
    },
    {
        "mod": f"{PACKAGE}.ExpressiveMinimalityAndFragment",
        "rel": "metamathematical-minimal-basis/MetamathematicalMinimalBasis/ExpressiveMinimalityAndFragment.lean",
        "expected": frozenset({
            f"{PACKAGE}.ExpressiveMinimalityAndFragment.relFormula_eval_substVars",
            f"{PACKAGE}.ExpressiveMinimalityAndFragment.anchorGraph_fBase_iff",
            f"{PACKAGE}.ExpressiveMinimalityAndFragment.anchorGraph_fPairFst_iff_exists",
            f"{PACKAGE}.ExpressiveMinimalityAndFragment.anchorGraph_fPairSnd_iff_exists",
            f"{PACKAGE}.ExpressiveMinimalityAndFragment.anchorGraph_fCompMem_iff_exists",
            f"{PACKAGE}.ExpressiveMinimalityAndFragment.translateToRel_exact",
            f"{PACKAGE}.ExpressiveMinimalityAndFragment.translateFromRel_exact",
            f"{PACKAGE}.ExpressiveMinimalityAndFragment.mutual_interpretation_corpus_fragment_and_typed_init",
            f"{PACKAGE}.ExpressiveMinimalityAndFragment.no_internal_unbounded_power",
            f"{PACKAGE}.ExpressiveMinimalityAndFragment.pairing_and_power_dichotomy",
            f"{PACKAGE}.ExpressiveMinimalityAndFragment.benchmark_exact_signature_characterization",
            f"{PACKAGE}.ExpressiveMinimalityAndFragment.fixed_seven_pillar_benchmark_minimality",
            f"{PACKAGE}.ExpressiveMinimalityAndFragment.no_benchmark_free_absolute_minimality",
            f"{PACKAGE}.ExpressiveMinimalityAndFragment.expressive_minimality_and_fragment_synthesis",
        }),
    },
    {
        "mod": f"{PACKAGE}.GoldAngluinIdentification",
        "rel": "metamathematical-minimal-basis/MetamathematicalMinimalBasis/GoldAngluinIdentification.lean",
        "expected": frozenset({
            f"{PACKAGE}.GoldAngluinIdentification.decodePrefix_encodePrefix",
            f"{PACKAGE}.GoldAngluinIdentification.gold_locking_sequence_impossible",
            f"{PACKAGE}.GoldAngluinIdentification.gold_superfinite_not_identifiable_under_mp",
            f"{PACKAGE}.GoldAngluinIdentification.angluin_tell_tale_of_locking_sequence",
            f"{PACKAGE}.GoldAngluinIdentification.angluin_tell_tale_sufficient",
            f"{PACKAGE}.GoldAngluinIdentification.gold_prefix_twin_cannot_certify_limit",
            f"{PACKAGE}.GoldAngluinIdentification.gold_evaluative_non_entails",
            f"{PACKAGE}.GoldAngluinIdentification.gold_angluin_synthesis",
        }),
    },
    {
        "mod": f"{PACKAGE}.FreeChoicePetriLiveness",
        "rel": "metamathematical-minimal-basis/MetamathematicalMinimalBasis/FreeChoicePetriLiveness.lean",
        "expected": frozenset({
            f"{PACKAGE}.FreeChoicePetriLiveness.commoner_empty_siphon_stays_empty",
            f"{PACKAGE}.FreeChoicePetriLiveness.commoner_marked_trap_stays_marked",
            f"{PACKAGE}.FreeChoicePetriLiveness.commoner_siphon_trap_deadlock_free",
            f"{PACKAGE}.FreeChoicePetriLiveness.commoner_free_choice_no_dead_at_maximal",
            f"{PACKAGE}.FreeChoicePetriLiveness.commoner_free_choice_live",
            f"{PACKAGE}.FreeChoicePetriLiveness.commoner_non_free_choice_deadlock_wall",
            f"{PACKAGE}.FreeChoicePetriLiveness.commoner_untrapped_siphon_deadlock_wall",
            f"{PACKAGE}.FreeChoicePetriLiveness.commoner_prefix_twin_cannot_certify_liveness",
            f"{PACKAGE}.FreeChoicePetriLiveness.commoner_evaluative_non_entails",
            f"{PACKAGE}.FreeChoicePetriLiveness.commoner_liveness_synthesis",
        }),
    },
    {
        "mod": PACKAGE,
        "rel": "metamathematical-minimal-basis/MetamathematicalMinimalBasis.lean",
        "expected": frozenset({
            f"{PACKAGE}.metamathematical_basis_master_synthesis",
            f"{PACKAGE}.metamathematical_basis_model_world_boundary",
            f"{PACKAGE}.metamathematical_basis_evaluative_boundary",
            f"{PACKAGE}.metamathematical_basis_cross_layer_bridge",
            f"{PACKAGE}.logical_calibration_closure_synthesis",
            f"{PACKAGE}.metamathematical_formal_closure_synthesis",
        }),
    },
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def name_words(full: str) -> list[str]:
    return [
        w.lower()
        for part in re.split(r"[._']", full)
        for w in re.findall(r"[A-Z]?[a-z]+|[A-Z]+(?![a-z])|[0-9]+", part)
    ]


def check_decl_name_hygiene(name: str, context: str) -> None:
    require("firewall" not in name.lower(), f"Forbidden Gate 3c 'firewall' in identifier {name!r} ({context})")
    bad_mkt = sorted(set(name_words(name)) & MARKET_WORDS)
    require(not bad_mkt, f"Forbidden MARKET_WORDS {bad_mkt} in identifier {name!r} ({context})")


def check_python_hygiene() -> None:
    for py_path in sorted(HERE.glob("*.py")):
        src = py_path.read_text(encoding="utf-8")
        require(PATH_LEAK not in src, f"Absolute home path leak in {py_path.name}")
        tree = ast.parse(src, filename=str(py_path))
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        require(not asserts, f"Bare assert found in {py_path.name}")


def strip_comments_lexical(src: str) -> str:
    """State-machine comment, string, & char-literal stripper preserving newlines."""
    out = list(src)
    index = depth = 0
    string = line = False
    n = len(src)
    while index < n:
        ch = src[index]
        pair = src[index : index + 2]
        width = 1
        if line:
            line = ch != "\n"
        elif depth:
            if pair in ("/-", "-/"):
                depth += 1 if pair == "/-" else -1
                width = 2
        elif string:
            if ch == "\\":
                width = min(2, n - index)
            elif ch == '"':
                string = False
        elif pair == "--":
            line = True
            width = 2
        elif pair == "/-":
            depth = 1
            width = 2
        elif ch == '"':
            string = True
        elif ch == "'" and (literal := CHAR_LITERAL.match(src, index)):
            width = literal.end() - index
        else:
            index += 1
            continue
        for pos in range(index, index + width):
            if out[pos] != "\n":
                out[pos] = " "
        index += width
    require(depth == 0, "Unclosed block comment in Lean source")
    require(not string, "Unclosed string literal in Lean source")
    return "".join(out)


def scan_source(
    path: Path,
    forbidden_imports: tuple[str, ...],
    allowed_imports: frozenset[str] | None = None,
) -> None:
    raw = path.read_text(encoding="utf-8")
    require(PATH_LEAK not in raw, f"Absolute home path leak in {path.name}")
    code = strip_comments_lexical(raw)
    for pat in FORBIDDEN_TOKENS:
        m = re.search(pat, code)
        if m is not None:
            require(False, f"Forbidden token {m.group(0)!r} ({pat!r}) in {path.name}")
    for m in re.finditer(r"\bimport\b\s+(?:all\s+)?([A-Za-z0-9_.«»]+)", code):
        mod = m.group(1).replace("«", "").replace("»", "")
        for bad in forbidden_imports:
            require(
                not (mod == bad or mod.startswith(bad + ".")),
                f"Forbidden import {mod!r} in {path.name}",
            )
        if allowed_imports is not None:
            require(
                mod in allowed_imports,
                f"Disallowed import {mod!r} in {path.name}; allowed={sorted(allowed_imports)}",
            )
    for ident in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", code):
        parts = [p.lower() for p in re.sub(r"([a-z0-9])([A-Z])", r"\1_\2", ident).split("_") if p]
        bad_mkt = sorted(set(parts) & MARKET_WORDS)
        require(not bad_mkt, f"Forbidden MARKET_WORDS identifier {ident!r} ({bad_mkt}) in {path.name}")
    for kind, decl in re.findall(
        r"^\s*(?:noncomputable\s+|protected\s+)*(theorem|def|abbrev|structure|inductive)\s+([^\s:(\[{⦃]+)",
        code,
        re.M,
    ):
        clean_decl = decl.split(".{")[0].rstrip(".")
        check_decl_name_hygiene(clean_decl, f"{path.name} ({kind})")
    # Gate 2: reject public theorems with `_h...` unused-style binders in signature headers.
    for header in re.findall(r"\btheorem\s+(.*?)(?::=|\bwhere\b)", code, re.S):
        m_u = re.search(r"[(\{⦃]\s*(?:[^\s:()\[\]{}⦃⦄]+\s+)*(_[A-Za-z][A-Za-z0-9_']*)\b", header)
        if m_u is not None and m_u.group(1).startswith("_h"):
            thm_name = header.split()[0] if header.split() else "<unknown>"
            require(False, f"Forbidden Gate 2 underscore premise {m_u.group(1)!r} on theorem {thm_name} in {path.name}")


def check_anti_drift_on_package(lean_files: list[tuple[str, str]]) -> dict[str, int]:
    if str(REPO_ROOT) not in sys.path:
        sys.path.insert(0, str(REPO_ROOT))
    from tools.research.tests import test_anti_drift_gates as gates  # noqa: E402

    theorems = gates.scan_theorems(lean_files)
    decls = gates.scan_declarations(lean_files)

    u_hits = gates.find_underscore_premises(theorems)
    require(not u_hits, f"Gate 2 unused underscore premises: {sorted(u_hits)}")

    fw2_hits = gates.find_empty_firewall2(theorems)
    require(not fw2_hits, f"Gate 3a empty Firewall-2 signatures: {fw2_hits}")

    tup_hits = gates.find_tuple_conjunctions(theorems)
    require(not tup_hits, f"Gate 3b pure tuple conjunctions: {sorted(tup_hits)}")

    fw_bp = gates.find_new_firewall_boilerplate(decls)
    require(not fw_bp, f"Gate 3c firewall boilerplate declarations: {sorted(fw_bp)}")

    root_text = (HERE / f"{PACKAGE}.lean").read_text(encoding="utf-8")
    require(len(SCOPE) >= 80, "Gate 4 SCOPE too short")
    require(
        bool(gates.LIMITATION_RE.search(SCOPE + "\n" + root_text[:4000])),
        "Gate 4 missing explicit limitations / failure walls",
    )

    thm_names = {t.full_name for t in theorems}
    for spec in MODULE_SPECS:
        missing = set(spec["expected"]) - thm_names
        require(not missing, f"Expected theorems missing from {spec['mod']}: {sorted(missing)}")

    return {
        "theorems": len(theorems),
        "declarations": len(decls),
    }


def lean_stdlib_dir() -> Path:
    proc = subprocess.run(
        ["lean", f"+{TOOLCHAIN}", "--print-libdir"],
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc.returncode == 0, f"lean --print-libdir failed: {proc.stderr}")
    return Path(proc.stdout.strip())


def run_lean_direct(args: list[str], lean_paths: list[Path], stdlib_dir: Path) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    env["BECOMING_LEAN_THREADS"] = "1"
    env["BECOMING_LEAN_SLOTS"] = "1"
    env["BECOMING_JOBS"] = "1"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["LEAN_PATH"] = ":".join([str(p) for p in lean_paths] + [str(stdlib_dir)])
    cmd = ["lean", f"+{TOOLCHAIN}", *args]
    return subprocess.run(
        cmd,
        cwd=str(LEAN_ROOT),
        capture_output=True,
        text=True,
        check=False,
        env=env,
    )


def compile_l1_prereqs(shared_dir: Path, stdlib_dir: Path) -> None:
    """Compile the 4 tiny L1 core prerequisites directly into `shared_dir` (no lake/Mathlib fetch)."""
    order = [
        "GenerativeCore",
        "Becoming.Kernel.Modal",
        "Becoming.Kernel.Diagonal",
        "Becoming.FinitePrefixFirewall",
    ]
    for mod in order:
        src = L1_PREREQ_SOURCES[mod]
        require(src.is_file(), f"Missing L1 prerequisite source {src}")
        out_olean = shared_dir.joinpath(*mod.split(".")).with_suffix(".olean")
        out_olean.parent.mkdir(parents=True, exist_ok=True)
        comp = run_lean_direct(["-o", str(out_olean), str(src)], [shared_dir], stdlib_dir)
        require(
            comp.returncode == 0,
            f"L1 prerequisite compile failed for {mod}:\nSTDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}",
        )


def is_compiler_helper(name: str, kind: str, has_decl_range: bool, parent_is_induct: bool) -> bool:
    if kind in ("ctor", "recursor"):
        return True
    if has_decl_range:
        return False
    if parent_is_induct and any(name.endswith(sfx) for sfx in COMPILER_SUFFIXES):
        return True
    if any(mark in name for mark in INTERNAL_SPLITTER_MARKERS):
        return True
    return False


def compile_and_audit_module(
    source_path: Path,
    mod_name: str,
    allowed_authored: frozenset[str],
    allowed_compiler: frozenset[str],
    forbidden_imports: tuple[str, ...],
    expected_theorems: frozenset[str],
    allowed_imports: frozenset[str] | None = None,
    extra_lean_paths: list[Path] | None = None,
    staging_dir: Path | None = None,
    stdlib_dir: Path | None = None,
) -> dict:
    """Compile unmodified `source_path` to `.olean` and audit via Lean kernel."""
    scan_source(source_path, forbidden_imports, allowed_imports=allowed_imports)
    stdlib = stdlib_dir if stdlib_dir is not None else lean_stdlib_dir()
    ctx = (
        contextlib.nullcontext(str(staging_dir))
        if staging_dir is not None
        else tempfile.TemporaryDirectory(prefix="_mmb1_olean_", dir=str(HERE))
    )
    with ctx as td:
        tmp_dir = Path(td)
        if staging_dir is None:
            compile_l1_prereqs(tmp_dir, stdlib)
        lean_paths = [tmp_dir] + list(extra_lean_paths or [])
        parts = mod_name.split(".")
        olean_path = tmp_dir.joinpath(*parts).with_suffix(".olean")
        olean_path.parent.mkdir(parents=True, exist_ok=True)
        comp = run_lean_direct(["-DwarningAsError=true", "-o", str(olean_path), str(source_path)], lean_paths, stdlib)
        require(
            comp.returncode == 0,
            f"Compile failed for {source_path.name}:\nSTDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}",
        )
        require(
            "warning:" not in (comp.stdout + comp.stderr).lower(),
            f"Unexpected Lean warning in {source_path.name}:\n{comp.stdout}\n{comp.stderr}",
        )

        safe_tag = "_".join(parts)
        audit_driver = tmp_dir / f"{safe_tag}EnvAudit.lean"
        audit_driver.write_text(
            f"""import Lean.Elab.Command
import Lean.Elab.Term
import Lean.Meta.Basic
import Lean.Util.CollectAxioms
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import {mod_name}

open Lean Elab Command Meta in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `{mod_name} | throwError "missing module {mod_name}"
  if h : idx.toNat < env.header.moduleData.size then
    for imp in (env.header.moduleData[idx.toNat]'h).imports do
      IO.println s!"AUDIT_IMPORT\\t{{imp.module}}"
  let mut nameToIdx : Lean.NameMap Nat := {{}}
  for i in [:env.header.moduleNames.size] do
    if hi : i < env.header.moduleNames.size then
      nameToIdx := nameToIdx.insert (env.header.moduleNames[i]'hi) i
  let mut visited : Array Bool := Array.replicate env.header.moduleNames.size false
  let mut queue : List Nat := [idx.toNat]
  visited := visited.set! idx.toNat true
  while !queue.isEmpty do
    match queue with
    | [] => break
    | cur :: rest =>
      queue := rest
      if hcur : cur < env.header.moduleData.size then
        for imp in (env.header.moduleData[cur]'hcur).imports do
          if let some ni := nameToIdx.find? imp.module then
            if hni : ni < visited.size then
              if !visited[ni]'hni then
                visited := visited.set! ni true
                IO.println s!"AUDIT_TRANS_IMPORT\\t{{imp.module}}"
                queue := ni :: queue
          else
            IO.println s!"AUDIT_TRANS_IMPORT\\t{{imp.module}}"
  for (name, cinfo) in env.constants.map₁.toList do
    if env.getModuleIdxFor? name == some idx then
      let axs ← liftCoreM <| Lean.collectAxioms name
      let dr ← liftCoreM <| findDeclarationRanges? name
      let parentIsInduct : Bool :=
        match env.find? name.getPrefix with
        | some (.inductInfo _) => true
        | _ =>
          match env.find? name.getPrefix.getPrefix with
          | some (.inductInfo _) => true
          | _ => false
      let isExt := Lean.isExtern env name
      let isImpl := (Lean.Compiler.getImplementedBy? env name).isSome
      let isUns := cinfo.isUnsafe
      let axStr := String.intercalate "," (axs.toList.map Name.toString)
      if let .thmInfo info := cinfo then
        if !name.isInternal && dr.isSome then
          liftTermElabM do
            lambdaTelescope info.value fun args body => do
              for arg in args do
                let decl ← arg.fvarId!.getDecl
                if (← isProp decl.type) && !body.containsFVar arg.fvarId! then
                  unless ← args.anyM (fun other => do return (← inferType other).containsFVar arg.fvarId!) do
                    throwError "unused theorem premise: {{name}} : {{decl.userName}}"
      let kind := match cinfo with
        | .thmInfo _ => "theorem"
        | .defnInfo _ => "def"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "ctor"
        | .recInfo _ => "recursor"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .quotInfo _ => "quot"
      IO.println s!"AUDIT_CONST\\t{{kind}}\\t{{name}}\\t{{dr.isSome}}\\t{{parentIsInduct}}\\t{{isExt}}\\t{{isImpl}}\\t{{isUns}}\\t{{axStr}}"
""",
            encoding="utf-8",
        )
        proc = run_lean_direct([str(audit_driver)], lean_paths, stdlib)
        require(
            proc.returncode == 0,
            f"Lean full-env audit failed on {source_path.name}:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
        )

        header_imports: list[str] = []
        transitive_imports: set[str] = set()
        authored_theorems: dict[str, list[str]] = {}
        authored_defs: dict[str, list[str]] = {}
        compiler_helpers: dict[str, list[str]] = {}
        total_env_constants = 0
        for line in proc.stdout.splitlines():
            if line.startswith("AUDIT_IMPORT\t"):
                imp = line.split("\t", 1)[1].strip()
                header_imports.append(imp)
                for bad in forbidden_imports:
                    require(
                        not (imp == bad or imp.startswith(bad + ".")),
                        f"Kernel header import violation {imp!r} in {source_path.name}",
                    )
            elif line.startswith("AUDIT_TRANS_IMPORT\t"):
                imp = line.split("\t", 1)[1].strip()
                transitive_imports.add(imp)
                for bad in forbidden_imports:
                    require(
                        not (imp == bad or imp.startswith(bad + ".")),
                        f"Transitive kernel import violation {imp!r} in {source_path.name}",
                    )
            elif line.startswith("AUDIT_CONST\t"):
                total_env_constants += 1
                parts_c = line.split("\t")
                require(len(parts_c) == 9, f"Malformed AUDIT_CONST line: {line}")
                _, kind, name, dr_str, pind_str, is_ext_str, is_impl_str, is_uns_str, ax_str = parts_c
                has_dr = dr_str == "true"
                parent_is_induct = pind_str == "true"
                require(is_ext_str != "true", f"Forbidden @[extern] constant {name} in {source_path.name}")
                require(is_impl_str != "true", f"Forbidden @[implemented_by] constant {name} in {source_path.name}")
                require(is_uns_str != "true", f"Forbidden unsafe constant {name} in {source_path.name}")
                axs = sorted([a for a in ax_str.split(",") if a])
                require(kind not in ("axiom", "opaque"), f"Forbidden {kind} declaration {name} in {source_path.name}")
                if is_compiler_helper(name, kind, has_dr, parent_is_induct):
                    extra = set(axs) - set(allowed_compiler)
                    require(not extra, f"Disallowed axioms {sorted(extra)} on compiler helper {name}")
                    compiler_helpers[name] = axs
                else:
                    check_decl_name_hygiene(name, f"{source_path.name} kernel {kind}")
                    extra = set(axs) - set(allowed_authored)
                    require(
                        not extra,
                        f"Disallowed axioms {sorted(extra)} on authored {kind} {name} (allowed={sorted(allowed_authored)})",
                    )
                    if kind == "theorem":
                        authored_theorems[name] = axs
                    else:
                        authored_defs[name] = axs

        missing = expected_theorems - set(authored_theorems.keys())
        require(not missing, f"Expected theorems missing from environment in {source_path.name}: {sorted(missing)}")

        return {
            "header_imports": sorted(header_imports),
            "transitive_import_count": len(transitive_imports),
            "total_env_constants": total_env_constants,
            "authored_theorem_count": len(authored_theorems),
            "authored_def_and_type_count": len(authored_defs),
            "compiler_helper_count": len(compiler_helpers),
            "authored_theorems": dict(sorted(authored_theorems.items())),
            "authored_defs": dict(sorted(authored_defs.items())),
            "declarations": (
                [{"name": k, "kind": "theorem", "axioms": v} for k, v in sorted(authored_theorems.items())]
                + [{"name": k, "kind": "definition", "axioms": v} for k, v in sorted(authored_defs.items())]
            ),
            "authored_union_axioms": sorted(
                {a for axs in list(authored_theorems.values()) + list(authored_defs.values()) for a in axs}
            ),
            "compiler_helpers_with_axioms": dict(sorted((k, v) for k, v in compiler_helpers.items() if v)),
        }


def run_tampers(force_static_only: bool = False) -> bool:
    tamper_script = HERE / "test_metamathematical_minimal_basis_tampers.py"
    require(tamper_script.exists(), f"Missing tamper suite {tamper_script}")
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    if force_static_only:
        env["EXACT_LEAN"] = "0"
    else:
        env.pop("EXACT_LEAN", None)
        env["LEAN_NUM_THREADS"] = "1"
        env["BECOMING_LEAN_THREADS"] = "1"
        env["BECOMING_LEAN_SLOTS"] = "1"
        env["BECOMING_JOBS"] = "1"
    proc = subprocess.run(
        [sys.executable, "-B", "-O", "-W", "error", "-m", "unittest", str(tamper_script), "-v"],
        cwd=str(HERE),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    require(
        proc.returncode == 0,
        f"Negative tamper suite failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
    )
    return True


def run_static_only(skip_tampers: bool = False) -> int:
    check_python_hygiene()
    lean_files: list[tuple[str, str]] = []
    sha_map: dict[str, str] = {}
    scanned: list[str] = []
    for spec in MODULE_SPECS:
        src_path = LEAN_ROOT / spec["rel"]
        require(src_path.exists(), f"Missing {src_path}")
        scan_source(src_path, ALL_FORBIDDEN_IMPORTS, allowed_imports=ALLOWED_DIRECT_IMPORTS[spec["mod"]])
        lean_files.append((spec["rel"], src_path.read_text(encoding="utf-8")))
        sha_map[spec["mod"]] = sha256_file(src_path)
        scanned.append(spec["mod"])

    counts = check_anti_drift_on_package(lean_files)
    tampers_ok = False if skip_tampers else run_tampers(force_static_only=True)
    print(json.dumps({
        "mode": "static-only",
        "status": "passed",
        "python_optimize": bool(sys.flags.optimize),
        "tampers_checked": tampers_ok,
        "scanned_modules": scanned,
        "theorem_count": counts["theorems"],
        "declaration_count": counts["declarations"],
        "source_sha256": sha_map,
        "exact_lean": 0,
    }, ensure_ascii=False, indent=2))
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--with-tampers", action="store_true", help="Run negative tamper suite (default on)")
    ap.add_argument("--skip-tampers", action="store_true")
    ap.add_argument("--check-only", action="store_true")
    ap.add_argument("--static-only", action="store_true", help="Run lexical/import/anti-drift scan + non-Lean tampers without invoking Lean")
    args = ap.parse_args()

    if args.static_only or os.environ.get("EXACT_LEAN") == "0":
        return run_static_only(skip_tampers=args.skip_tampers)

    check_python_hygiene()
    stdlib_dir = lean_stdlib_dir()

    lean_files: list[tuple[str, str]] = []
    modules_out: list[dict] = []
    source_paths: dict[str, str] = {}
    source_sha256: dict[str, str] = {}
    total_thms = 0
    total_defs = 0
    total_env = 0

    with tempfile.TemporaryDirectory(prefix="_mmb1_olean_", dir=str(HERE)) as shared_td:
        shared_dir = Path(shared_td)
        compile_l1_prereqs(shared_dir, stdlib_dir)
        for spec in MODULE_SPECS:
            mod_name = spec["mod"]
            src_path = LEAN_ROOT / spec["rel"]
            require(src_path.exists(), f"Missing {src_path}")
            lean_files.append((spec["rel"], src_path.read_text(encoding="utf-8")))
            audit = compile_and_audit_module(
                src_path,
                mod_name,
                allowed_authored=frozenset(),
                allowed_compiler=frozenset(),
                forbidden_imports=ALL_FORBIDDEN_IMPORTS,
                expected_theorems=spec["expected"],
                allowed_imports=ALLOWED_DIRECT_IMPORTS[mod_name],
                staging_dir=shared_dir,
                stdlib_dir=stdlib_dir,
            )
            sha = sha256_file(src_path)
            modules_out.append({
                "module": mod_name,
                "file": spec["rel"],
                "sha256": sha,
                "layer": "L1",
                "layer_role": "L1-zero-axiom-core",
                "axiom_policy": "zero-axiom-all (Init-only; zero propext; zero transitive Mathlib/KD1)",
                **audit,
            })
            source_paths[mod_name] = spec["rel"]
            source_sha256[mod_name] = sha
            total_thms += audit["authored_theorem_count"]
            total_defs += audit["authored_def_and_type_count"]
            total_env += audit["total_env_constants"]

    check_anti_drift_on_package(lean_files)
    tampers_ok = False if args.skip_tampers else run_tampers(force_static_only=False)

    if args.check_only:
        require(RECEIPT_FILE.exists(), f"--check-only requires existing receipt {RECEIPT_FILE}")
        committed = json.loads(RECEIPT_FILE.read_text(encoding="utf-8"))
        require(committed.get("status") == "passed", "Committed receipt status != passed")
        require(committed.get("tampers_checked") is True, "Committed receipt tampers_checked != True")
        require(committed.get("scope") == SCOPE, "Committed receipt scope differs from checker SCOPE")
        require(committed.get("modules") == modules_out, "Committed receipt modules differ from live kernel audit")
        require(PATH_LEAK not in json.dumps(committed), "Absolute home path leak in committed receipt")
        print(json.dumps({
            "mode": "check-only",
            "status": "passed",
            "python_optimize": bool(sys.flags.optimize),
            "tampers_checked": tampers_ok,
            "total_authored_theorems": total_thms,
            "total_authored_declarations": total_thms + total_defs,
            "total_env_constants": total_env,
            "authored_axioms": [],
            "receipt_preserved": True,
            "receipt_sha256": sha256_file(RECEIPT_FILE),
        }, ensure_ascii=False, indent=2))
        return 0

    receipt = {
        "schema_version": 3,
        "package": PACKAGE,
        "bridge_module": PACKAGE,
        "row": "MMB1+MMB2+I67+MMB3",
        "status": "passed",
        "python_optimize": bool(sys.flags.optimize),
        "toolchain": TOOLCHAIN,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "tampers_checked": tampers_ok,
        "scope": SCOPE,
        "source_paths": source_paths,
        "source_sha256": source_sha256,
        "modules": modules_out,
        "total_authored_theorems": total_thms,
        "total_authored_declarations": total_thms + total_defs,
        "total_env_constants": total_env,
    }
    receipt_text = json.dumps(receipt, ensure_ascii=False, indent=2) + "\n"
    require(PATH_LEAK not in receipt_text, "Absolute home path leak in generated receipt")
    RECEIPT_FILE.write_text(receipt_text, encoding="utf-8")
    print(json.dumps({
        "mode": "write-receipt",
        "status": receipt["status"],
        "python_optimize": receipt["python_optimize"],
        "tampers_checked": receipt["tampers_checked"],
        "total_authored_theorems": total_thms,
        "total_authored_declarations": receipt["total_authored_declarations"],
        "total_env_constants": total_env,
        "authored_axioms": [],
        "receipt_rel": "metamathematical-minimal-basis/metamathematical-minimal-basis-verification.json",
        "receipt_sha256": sha256_file(RECEIPT_FILE),
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
