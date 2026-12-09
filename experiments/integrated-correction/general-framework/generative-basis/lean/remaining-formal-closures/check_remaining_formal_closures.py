#!/usr/bin/env python3
"""Hardened `-B -O`-safe verifier for `RemainingFormalClosures` (`Row I2891011` + `Row RFC2`, 8 L1 `0`-axiom `Init`-only modules).

Zero bare `assert` statements; every invariant uses `require(...)`.
Enforces without modifying `lakefile.toml`, `periphery-manifest.json`, `08-METHOD.md`,
`Becoming.*`, `records/`, `regions.json`, `tests.json`, or any global hotspot:
1. Stateful lexical comment, string, & char-literal stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`, `'...'`).
2. Forbidden-token, `MARKET_WORDS`, literal home-path, strict import allowlist, and Gate 2/3a/3b/3c/4
   scanner across all 6 `RemainingFormalClosures` modules.
3. Unmodified `.olean` compilation under `leanprover/lean4:v4.30.0-rc2` (`-DwarningAsError=true`,
   `LEAN_NUM_THREADS=1`, `BECOMING_LEAN_THREADS=1`, `BECOMING_LEAN_SLOTS=1`, `BECOMING_JOBS=1`,
   0 errors, 0 warnings), explicitly serialized on `BO10` `lean-light-*.lock` (`lane="light"`),
   reusing prebuilt read-only `Becoming.*` `.olean`s or compiling any missing `Becoming.*` L1
   prerequisites directly into an isolated temporary directory (zero `Mathlib`, zero `lake` clone).
4. Full Lean kernel `Environment` audit via `Lean.collectAxioms`, `env.getModuleIdxFor?`,
   transitive `env.header.moduleData` DFS traversal (forbidding `Mathlib`, `UniversalKernel`,
   `QuantumOperatorLayer`, `OperationalSpace`, `UmegakiDPI`, `QuantumMultiBody`,
   `ConstructiveSynthesis`, `Lean`), `Lean.isExtern`, `Lean.Compiler.getImplementedBy?`,
   `isUnsafe`, and `lambdaTelescope` unused-premise checks — requiring strictly `[]` (`0` axioms,
   zero `propext`, zero `Classical.choice`, zero `Quot.sound`) across ALL authored declarations
   (and at most `propext` on Lean-generated `injEq` compiler helpers).
5. Python `-B -O` hygiene (zero bare `assert`, zero literal home paths) and frozen/hotspot check.
6. Execution of `test_remaining_formal_closures_tampers.py` under `-B -O` (`--with-tampers` / default,
   skipped only when `--skip-tampers` is given), plus `--static-only` and `--check-only` modes.

## Limitations & Failure Walls (Rule 2)
Static scans, Lean kernel compilation, and 0-axiom verification confirm formal syntactic and
kernel validity inside the `PathsOneObjectFor`, `FurtherGen`, `worldOrgRel`, `ContRel`,
`MetabolicCoupling`, `ValidCourse`, `OpenWholeTrace`, `HoareLift`, `SmythLift`, and
`CrossStandpointUnanimous` models only. They never prove empirical correspondence with real
lineages, ecological systems, or AI training runs (Rule 2), never certify eternal persistence,
absence of splits/merges, or absence of bypass from finite prefixes (`验 ⊭`,
`NEVER_CERTIFIED_BY_FINITE_LOGS`), and never derive normative orientation or risk rules from
pure structural dynamics (`独 ⊭`, `ParamIndep.cannot_entail`).
"""
from __future__ import annotations

import argparse
import ast
from contextlib import nullcontext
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
PACKAGE = "RemainingFormalClosures"
RECEIPT_FILE = HERE / "remaining-formal-closures-verification.json"
HOME_PATH_NEEDLE = "/" + "Users" + "/"

MARKET_WORDS = (
    "cost",
    "budget",
    "pay",
    "price",
    "spend",
    "credit",
    "fee",
    "profit",
    "fund",
    "charge",
    "accounting",
)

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
    r"#eval\b",
    r"#reduce\b",
    r"#exit\b",
    r"\bfunext\b",
    r"\bby_cases\b",
    r"\bClassical\.",
    r"\b(?:have|let)\s+_\s*:=",
    r"\bmacro\b",
    r"\bmacro_rules\b",
    r"\bsyntax\b",
    r"\belab\b",
    r"\brun_cmd\b",
    r"\binitialize\b",
)

FORBIDDEN_TRANSITIVE_PREFIXES = (
    "Mathlib",
    "UniversalKernel",
    "QuantumOperatorLayer",
    "OperationalSpace",
    "UmegakiDPI",
    "QuantumMultiBody",
    "ConstructiveSynthesis",
    "Lean",
)

MODULES: tuple[tuple[str, str], ...] = (
    ("RemainingFormalClosures.Item1FrontierScaleLift", "RemainingFormalClosures/Item1FrontierScaleLift.lean"),
    ("RemainingFormalClosures.Item2GenerativeLiving", "RemainingFormalClosures/Item2GenerativeLiving.lean"),
    ("RemainingFormalClosures.Item8SplitMergeIdentity", "RemainingFormalClosures/Item8SplitMergeIdentity.lean"),
    ("RemainingFormalClosures.Item9DescendantCoupling", "RemainingFormalClosures/Item9DescendantCoupling.lean"),
    ("RemainingFormalClosures.Item10MultiStepBeyondOptima", "RemainingFormalClosures/Item10MultiStepBeyondOptima.lean"),
    ("RemainingFormalClosures.Item11ConditionedLifting", "RemainingFormalClosures/Item11ConditionedLifting.lean"),
    ("RemainingFormalClosures.Item12BlanketDelayNucleation", "RemainingFormalClosures/Item12BlanketDelayNucleation.lean"),
    ("RemainingFormalClosures", "RemainingFormalClosures.lean"),
)

ALLOWED_IMPORTS: dict[str, frozenset[str]] = {
    "RemainingFormalClosures.Item1FrontierScaleLift": frozenset({
        "Becoming.Kernel.Modal",
        "Becoming.Kernel.DissipativeOpen",
        "Becoming.Optimum",
        "Becoming.OverExchange",
        "Becoming.Locality",
        "Becoming.FinitePrefixFirewall",
        "Becoming.EvaluativeIndependence",
    }),
    "RemainingFormalClosures.Item2GenerativeLiving": frozenset({
        "Becoming.Kernel.Modal",
        "Becoming.Relevance",
        "Becoming.Direction",
        "Becoming.EvaluativeIndependence",
        "Becoming.FinitePrefixFirewall",
    }),
    "RemainingFormalClosures.Item8SplitMergeIdentity": frozenset({
        "Becoming.Kernel.Modal",
        "Becoming.RelationalIdentity",
        "Becoming.World",
        "Becoming.WhatLasts",
        "Becoming.Testing",
        "Becoming.FinitePrefixFirewall",
        "Becoming.EvaluativeIndependence",
    }),
    "RemainingFormalClosures.Item9DescendantCoupling": frozenset({
        "Becoming.Kernel.Modal",
        "Becoming.Transmission",
        "Becoming.World",
        "Becoming.WhatLasts",
        "Becoming.FinitePrefixFirewall",
        "Becoming.EvaluativeIndependence",
    }),
    "RemainingFormalClosures.Item10MultiStepBeyondOptima": frozenset({
        "Becoming.Kernel.Modal",
        "Becoming.Optimum",
        "Becoming.DrawnBeyond",
        "Becoming.FinitePrefixFirewall",
        "Becoming.EvaluativeIndependence",
    }),
    "RemainingFormalClosures.Item11ConditionedLifting": frozenset({
        "Becoming.Kernel.Modal",
        "Becoming.Lifting",
        "Becoming.Relevance",
        "Becoming.Direction",
        "Becoming.Ranking",
        "Becoming.FinitePrefixFirewall",
        "Becoming.EvaluativeIndependence",
    }),
    "RemainingFormalClosures.Item12BlanketDelayNucleation": frozenset({
        "Becoming.Kernel.Modal",
        "Becoming.Kernel.DissipativeOpen",
        "Becoming.FinitePrefixFirewall",
        "Becoming.EvaluativeIndependence",
    }),
    "RemainingFormalClosures": frozenset({
        "Becoming.Kernel.Modal",
        "Becoming.FinitePrefixFirewall",
        "Becoming.EvaluativeIndependence",
        "RemainingFormalClosures.Item1FrontierScaleLift",
        "RemainingFormalClosures.Item2GenerativeLiving",
        "RemainingFormalClosures.Item8SplitMergeIdentity",
        "RemainingFormalClosures.Item9DescendantCoupling",
        "RemainingFormalClosures.Item10MultiStepBeyondOptima",
        "RemainingFormalClosures.Item11ConditionedLifting",
        "RemainingFormalClosures.Item12BlanketDelayNucleation",
    }),
}

EXPECTED_THEOREMS: dict[str, frozenset[str]] = {
    "RemainingFormalClosures.Item1FrontierScaleLift": frozenset({
        "RemainingFormalClosures.Item1FrontierScaleLift.withAct_frontier_broken",
        "RemainingFormalClosures.Item1FrontierScaleLift.withAct_frontier_breaks_below",
        "RemainingFormalClosures.Item1FrontierScaleLift.withAct_frontier_keeps_stepwise",
        "RemainingFormalClosures.Item1FrontierScaleLift.withAct_frontier_exhausts",
        "RemainingFormalClosures.Item1FrontierScaleLift.withAct_frontier_rebuilds",
        "RemainingFormalClosures.Item1FrontierScaleLift.withAct_frontier_ends_drawn_first",
        "RemainingFormalClosures.Item1FrontierScaleLift.withRest_change_recurs_iff",
        "RemainingFormalClosures.Item1FrontierScaleLift.exchangeLaw_change_recurs_iff",
        "RemainingFormalClosures.Item1FrontierScaleLift.scale_frontier_keeps_stepwise",
        "RemainingFormalClosures.Item1FrontierScaleLift.scale_frontier_broken_of_peak_below",
        "RemainingFormalClosures.Item1FrontierScaleLift.scale_frontier_rebuilds_monotone",
        "RemainingFormalClosures.Item1FrontierScaleLift.scale_frontier_archimedean_exhausts",
        "RemainingFormalClosures.Item1FrontierScaleLift.dense_scale_frontier_escapes_fixed_quantum_wall",
        "RemainingFormalClosures.Item1FrontierScaleLift.item1_frontier_prefix_noncertification",
        "RemainingFormalClosures.Item1FrontierScaleLift.item1_frontier_cannot_entail_normative",
    }),
    "RemainingFormalClosures.Item2GenerativeLiving": frozenset({
        "RemainingFormalClosures.Item2GenerativeLiving.gen_livingSignificance_iff_restricted_sig",
        "RemainingFormalClosures.Item2GenerativeLiving.paths_one_object_iff_all_living",
        "RemainingFormalClosures.Item2GenerativeLiving.gen_extension_of_widens_with_gen",
        "RemainingFormalClosures.Item2GenerativeLiving.gen_narrowed_not_chosen",
        "RemainingFormalClosures.Item2GenerativeLiving.gen_grounded_widening_selected",
        "RemainingFormalClosures.Item2GenerativeLiving.lexGenMore_iff_widens_of_all_gen",
        "RemainingFormalClosures.Item2GenerativeLiving.SterileBystander.gen_living_breaks_unrestricted_converse",
        "RemainingFormalClosures.Item2GenerativeLiving.SterileBystander.widens_not_gen_extension_wall",
        "RemainingFormalClosures.Item2GenerativeLiving.SterileBystander.other_more_separates_from_widens_wall",
        "RemainingFormalClosures.Item2GenerativeLiving.item2_finite_prefix_cannot_certify_further_gen",
        "RemainingFormalClosures.Item2GenerativeLiving.item2_gen_living_param_indep_wall",
    }),
    "RemainingFormalClosures.Item8SplitMergeIdentity": frozenset({
        "RemainingFormalClosures.Item8SplitMergeIdentity.world_org_continuations_coset",
        "RemainingFormalClosures.Item8SplitMergeIdentity.world_org_fixed_iff_orbit",
        "RemainingFormalClosures.Item8SplitMergeIdentity.structural_drift_admits_no_reidentify",
        "RemainingFormalClosures.Item8SplitMergeIdentity.OrgTieBreak.org_relation_fixes_equal_standing",
        "RemainingFormalClosures.Item8SplitMergeIdentity.OrgTieBreak.org_twins_continue_as_other",
        "RemainingFormalClosures.Item8SplitMergeIdentity.unique_forward_trajectory_iff_no_split",
        "RemainingFormalClosures.Item8SplitMergeIdentity.unique_backward_ancestry_iff_no_merge",
        "RemainingFormalClosures.Item8SplitMergeIdentity.split_daughters_inherit_closed_invariant",
        "RemainingFormalClosures.Item8SplitMergeIdentity.merge_target_inherits_closed_invariant",
        "RemainingFormalClosures.Item8SplitMergeIdentity.merge_fiber_split_erases_ancestry",
        "RemainingFormalClosures.Item8SplitMergeIdentity.SplitWitness.split_witness_holds",
        "RemainingFormalClosures.Item8SplitMergeIdentity.MergeWitness.merge_witness_holds",
        "RemainingFormalClosures.Item8SplitMergeIdentity.item8_finite_prefix_cannot_certify_no_split_merge",
        "RemainingFormalClosures.Item8SplitMergeIdentity.item8_identity_cannot_entail_normative",
    }),
    "RemainingFormalClosures.Item9DescendantCoupling": frozenset({
        "RemainingFormalClosures.Item9DescendantCoupling.descendant_depends_on_giver_drawn_of_coupling",
        "RemainingFormalClosures.Item9DescendantCoupling.dependsOnDrawn_of_closed_carrying_pathway",
        "RemainingFormalClosures.Item9DescendantCoupling.inherits_of_closed_carrying",
        "RemainingFormalClosures.Item9DescendantCoupling.world_transmitting_of_closed_carrying",
        "RemainingFormalClosures.Item9DescendantCoupling.descendant_requires_giver_drawn_iff",
        "RemainingFormalClosures.Item9DescendantCoupling.multi_gen_coupling_preserves_dependence",
        "RemainingFormalClosures.Item9DescendantCoupling.DecouplingWalls.metabolic_bypass_decouples_wall",
        "RemainingFormalClosures.Item9DescendantCoupling.DecouplingWalls.exogenous_niche_breaks_dependsOnDrawn_wall",
        "RemainingFormalClosures.Item9DescendantCoupling.DecouplingWalls.uncoupled_transfer_wall",
        "RemainingFormalClosures.Item9DescendantCoupling.DecouplingWalls.forms_anew_from_drawing_without_giver_dependence_wall",
        "RemainingFormalClosures.Item9DescendantCoupling.item9_finite_prefix_cannot_certify_no_bypass",
        "RemainingFormalClosures.Item9DescendantCoupling.item9_coupling_cannot_entail_normative",
    }),
    "RemainingFormalClosures.Item10MultiStepBeyondOptima": frozenset({
        "RemainingFormalClosures.Item10MultiStepBeyondOptima.multistep_balance_identity",
        "RemainingFormalClosures.Item10MultiStepBeyondOptima.multistep_end_le_noDraw",
        "RemainingFormalClosures.Item10MultiStepBeyondOptima.multistep_valued_le_bound",
        "RemainingFormalClosures.Item10MultiStepBeyondOptima.multistep_zero_draw_attains_and_beats_one_step",
        "RemainingFormalClosures.Item10MultiStepBeyondOptima.v_eq_one_indifferent_wall",
        "RemainingFormalClosures.Item10MultiStepBeyondOptima.constrained_peak_le_ceiling_bound",
        "RemainingFormalClosures.Item10MultiStepBeyondOptima.ceilingHold_valid_and_attains",
        "RemainingFormalClosures.Item10MultiStepBeyondOptima.unreachable_peak_gap_wall",
        "RemainingFormalClosures.Item10MultiStepBeyondOptima.outside_mbr_preserves_need_iff",
        "RemainingFormalClosures.Item10MultiStepBeyondOptima.non_mbr_long_horizon_strict_dominance",
        "RemainingFormalClosures.Item10MultiStepBeyondOptima.suboptimal_overdraw_still_breaks",
        "RemainingFormalClosures.Item10MultiStepBeyondOptima.open_whole_multistep_balance",
        "RemainingFormalClosures.Item10MultiStepBeyondOptima.external_replenishment_shields_beyond_iff",
        "RemainingFormalClosures.Item10MultiStepBeyondOptima.external_cutoff_collapse_wall",
        "RemainingFormalClosures.Item10MultiStepBeyondOptima.item10_finite_prefix_cannot_certify_self_sustaining",
        "RemainingFormalClosures.Item10MultiStepBeyondOptima.item10_optima_cannot_entail_normative",
    }),
    "RemainingFormalClosures.Item11ConditionedLifting": frozenset({
        "RemainingFormalClosures.Item11ConditionedLifting.all_lifts_agree_on_singletons",
        "RemainingFormalClosures.Item11ConditionedLifting.unanimous_implies_hoare_and_smyth",
        "RemainingFormalClosures.Item11ConditionedLifting.cross_standpoint_unanimous_iff_liftExtension",
        "RemainingFormalClosures.Item11ConditionedLifting.unrestricted_widening_lift_iff",
        "RemainingFormalClosures.Item11ConditionedLifting.unrestricted_lifted_reason_all_standpoints",
        "RemainingFormalClosures.Item11ConditionedLifting.unrestricted_lift_coherent_excludes_narrowed",
        "RemainingFormalClosures.Item11ConditionedLifting.mixed_high_three_way_separation",
        "RemainingFormalClosures.Item11ConditionedLifting.MixedRiskUnderUnrestricted.mixed_risk_incomparable_under_unrestricted",
        "RemainingFormalClosures.Item11ConditionedLifting.dead_response_vacuity_wall",
        "RemainingFormalClosures.Item11ConditionedLifting.item11_finite_prefix_cannot_certify_unanimous_lift",
        "RemainingFormalClosures.Item11ConditionedLifting.item11_lifting_choice_cannot_entail_risk_rule",
    }),
    "RemainingFormalClosures.Item12BlanketDelayNucleation": frozenset({
        "RemainingFormalClosures.Item12BlanketDelayNucleation.endogenous_blanket_screens_off_external",
        "RemainingFormalClosures.Item12BlanketDelayNucleation.endogenous_blanket_multistep_screening",
        "RemainingFormalClosures.Item12BlanketDelayNucleation.minimal_screening_blanket_characterization",
        "RemainingFormalClosures.Item12BlanketDelayNucleation.direct_leak_breaks_blanket_fiberSplit_wall",
        "RemainingFormalClosures.Item12BlanketDelayNucleation.open_carrier_delay_within_ceiling_preserves_scope",
        "RemainingFormalClosures.Item12BlanketDelayNucleation.open_carrier_split_merge_preserves_delayed_viability",
        "RemainingFormalClosures.Item12BlanketDelayNucleation.open_carrier_excess_delay_overshoot_collapse_wall",
        "RemainingFormalClosures.Item12BlanketDelayNucleation.both_equilibria_fixed_param_graph",
        "RemainingFormalClosures.Item12BlanketDelayNucleation.universal_nucleation_barrier_lower_bound",
        "RemainingFormalClosures.Item12BlanketDelayNucleation.uniform_min_degree_barrier_lower_bound",
        "RemainingFormalClosures.Item12BlanketDelayNucleation.parametric_clustered_minority_nucleation_escape",
        "RemainingFormalClosures.Item12BlanketDelayNucleation.delay_induced_nucleation_hysteresis_wall",
        "RemainingFormalClosures.Item12BlanketDelayNucleation.item12_blanket_delay_prefix_noncertification",
        "RemainingFormalClosures.Item12BlanketDelayNucleation.item12_blanket_delay_cannot_entail_normative",
    }),
    "RemainingFormalClosures": frozenset({
        "RemainingFormalClosures.remaining_formal_closures_master_synthesis",
        "RemainingFormalClosures.remaining_formal_closures_dual_boundaries",
        "RemainingFormalClosures.remaining_formal_closures_item1_item12_extension",
    }),
}

FROZEN_OR_HOTSPOT_PATHS = (
    "experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml",
    "experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json",
    "experiments/integrated-correction/general-framework/generative-basis/lean/lean-architecture.json",
    "_process/FOUNDATION-FREEZE-v1.json",
    "theories/becoming/chapters/08-METHOD.md",
    "theories/becoming/results/records/",
    "theories/becoming/results/data/regions.json",
    "theories/becoming/results/data/tests.json",
    "papers/CATALOG.json",
    "papers/README.md",
    "sources/README.md",
    "_process/DIRECTIVE-INDEX.md",
    "_process/architecture/generated-manifest.json",
    "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/",
)

L1_SEARCH_DIRS: tuple[Path, ...] = (
    LEAN_ROOT,
    LEAN_ROOT / "becoming",
    LEAN_ROOT / "deeper",
    LEAN_ROOT / "inquiry-root" / "sufficiency",
    LEAN_ROOT / "inquiry-root",
    LEAN_ROOT / "conditional",
)

SCOPE = (
    "Formal Theory (`理 ⊢`) strictly 0-axiom (`[]`) Init-only L1 Lean 4 package for Row `I2891011` + `Row RFC2` "
    "(`RemainingFormalClosures`: Item1FrontierScaleLift, Item2GenerativeLiving, Item8SplitMergeIdentity, "
    "Item9DescendantCoupling, Item10MultiStepBeyondOptima, Item11ConditionedLifting, "
    "Item12BlanketDelayNucleation, and root barrel RemainingFormalClosures.lean), "
    "closing the local formal open items of `08-METHOD.md` (#open-items-ranked Items 1, 2, 8, 9, 10, 11, 12). "
    "Disjoint from `Becoming.*` Core (`U4B` Wave F2), `FM4` (`records/`, `regions.json`, `tests.json`), "
    "`OpenCarrierIdentity` (`OCB1`/`OCB2`), `EvaluativeLegitimacy` (`JL1`), `DMF1`, and all global hotspots. "
    "Limitations & failure walls (Rule 2): empirical correspondence with real systems is outside the proof; "
    "finite prefixes never certify eternal persistence, absence of splits/merges, or absence of bypass (`验 ⊭`); "
    "pure structural mechanics never entail normative orientations or risk rules (`独 ⊭`)."
)

CHAR_LITERAL = re.compile(r"(?<![\w'])'(?:[^'\\\n]|\\(?:x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|[^\n]))'")
MARKET_WORD_RE = re.compile(r"\b(?:" + "|".join(MARKET_WORDS) + r")\b", re.I)

COMPILER_SUFFIXES = (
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


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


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


def check_python_hygiene() -> None:
    for py_path in sorted(HERE.glob("*.py")):
        src = py_path.read_text(encoding="utf-8")
        require(HOME_PATH_NEEDLE not in src, f"Absolute home path found in {py_path.name}")
        tree = ast.parse(src, filename=str(py_path))
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        require(not asserts, f"Bare assert found in {py_path.name}")


def scan_source(path: Path, mod_name: str) -> None:
    text = path.read_text(encoding="utf-8")
    require(HOME_PATH_NEEDLE not in text, f"Absolute home path found in {path.name}")
    m_mkt = MARKET_WORD_RE.search(text)
    require(m_mkt is None, f"Forbidden MARKET_WORDS token {m_mkt.group(0) if m_mkt else ''!r} in {path.name}")
    code = strip_comments_lexical(text)
    for ident in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", code):
        parts = [p.lower() for p in re.sub(r"([a-z0-9])([A-Z])", r"\1_\2", ident).split("_") if p]
        for w in MARKET_WORDS:
            require(
                w not in parts,
                f"Forbidden MARKET_WORDS identifier {ident!r} in {path.name}",
            )
    for pat in FORBIDDEN_TOKENS:
        m = re.search(pat, code)
        require(m is None, f"Forbidden token {pat!r} ({m.group(0) if m else ''!r}) found in {path.name}")
    allowed = ALLOWED_IMPORTS[mod_name]
    for m in re.finditer(r"\bimport\b\s+(?:all\s+)?([A-Za-z0-9_.«»]+)", code):
        imp = m.group(1).replace("«", "").replace("»", "")
        for bad in FORBIDDEN_TRANSITIVE_PREFIXES:
            require(
                not (imp == bad or imp.startswith(bad + ".")),
                f"Forbidden import {imp!r} in {mod_name} ({path.name})",
            )
        require(
            imp in allowed,
            f"Disallowed import {imp!r} in {mod_name} ({path.name}); allowed={sorted(allowed)}",
        )
    for kind, decl in re.findall(
        r"^\s*(?:noncomputable\s+|protected\s+)*(theorem|def|abbrev|structure|inductive)\s+([^\s:(\[{⦃]+)",
        code,
        re.M,
    ):
        clean_decl = decl.split(".{")[0].rstrip(".")
        require(
            "firewall" not in clean_decl.lower(),
            f"Gate 3c forbidden 'firewall' in declaration {clean_decl!r} ({kind}) in {path.name}",
        )
    for header in re.findall(r"\btheorem\s+(.*?)(?::=|\bwhere\b)", code, re.S):
        m_u = re.search(r"[(\{⦃]\s*(?:[^\s:()\[\]{}⦃⦄]+\s+)*(_[A-Za-z][A-Za-z0-9_']*)\b", header)
        if m_u is not None:
            thm_name = header.split()[0] if header.split() else "<unknown>"
            require(
                False,
                f"Gate 2 underscore binder {m_u.group(1)!r} on theorem {thm_name} in {path.name}",
            )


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

    root_text = (HERE / "RemainingFormalClosures.lean").read_text(encoding="utf-8")
    require(len(SCOPE) >= 80, "Gate 4 SCOPE too short")
    require(
        bool(gates.LIMITATION_RE.search(SCOPE + "\n" + root_text[:4000])),
        "Gate 4 missing explicit limitations / failure walls",
    )

    thm_names = {t.full_name for t in theorems}
    for mod_name, expected in EXPECTED_THEOREMS.items():
        missing = set(expected) - thm_names
        require(not missing, f"Expected theorems missing from {mod_name}: {sorted(missing)}")

    return {
        "theorems": len(theorems),
        "declarations": len(decls),
    }


def _find_l1_source(mod_name: str) -> Path | None:
    rel = mod_name.replace(".", "/") + ".lean"
    for d in L1_SEARCH_DIRS:
        cand = d / rel
        if cand.is_file():
            return cand
    return None


def _topological_l1_deps(roots: list[str]) -> list[tuple[str, Path]]:
    seen: set[str] = set()
    order: list[tuple[str, Path]] = []

    def dfs(m: str) -> None:
        if m in seen or m == "Init" or m.startswith("Init."):
            return
        src = _find_l1_source(m)
        require(src is not None, f"Unable to locate L1 prerequisite module {m!r}")
        if src is None:
            return
        code = strip_comments_lexical(src.read_text(encoding="utf-8"))
        for imp in re.findall(r"^\s*import\s+(?:all\s+)?([A-Za-z0-9_.]+)", code, re.M):
            dfs(imp)
        seen.add(m)
        order.append((m, src))

    for r in roots:
        dfs(r)
    return order


def _lake_lib_search_dirs() -> list[Path]:
    dirs: list[Path] = []
    local_lib = LEAN_ROOT / ".lake" / "build" / "lib" / "lean"
    if local_lib.is_dir():
        dirs.append(local_lib)
    proc = subprocess.run(
        ["git", "rev-parse", "--git-common-dir"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode == 0:
        common_git = Path(proc.stdout.strip())
        if not common_git.is_absolute():
            common_git = (REPO_ROOT / common_git).resolve()
        common_root = common_git.parent
        common_lib = (
            common_root
            / "experiments/integrated-correction/general-framework/generative-basis/lean/.lake/build/lib/lean"
        )
        if common_lib.is_dir() and common_lib not in dirs:
            dirs.append(common_lib)
    return dirs


def _light_lean_slot():
    becoming_dir = LEAN_ROOT / "becoming"
    if str(becoming_dir) not in sys.path:
        sys.path.insert(0, str(becoming_dir))
    try:
        import check_becoming  # noqa: E402
        return check_becoming.lean_slot(lane="light")
    except Exception:
        return nullcontext()


def _lean_stdlib_dir() -> Path:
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
    all_paths = [str(p) for p in lean_paths] + [str(stdlib_dir)]
    env["LEAN_PATH"] = ":".join(all_paths)
    cmd = ["lean", f"+{TOOLCHAIN}", *args]
    return subprocess.run(
        cmd,
        cwd=str(LEAN_ROOT),
        capture_output=True,
        text=True,
        check=False,
        env=env,
    )


def build_and_audit_all() -> dict[str, dict]:
    stdlib_dir = _lean_stdlib_dir()
    extra_search = _lake_lib_search_dirs()

    direct_l1_roots = sorted({
        imp
        for imps in ALLOWED_IMPORTS.values()
        for imp in imps
        if not imp.startswith(PACKAGE)
    })
    l1_deps = _topological_l1_deps(direct_l1_roots)

    with _light_lean_slot(), tempfile.TemporaryDirectory(prefix="_i2891011_olean_", dir=str(HERE)) as td:
        tmp_dir = Path(td)
        lean_paths = [tmp_dir] + extra_search

        for dep_mod, dep_src in l1_deps:
            rel_olean = dep_mod.replace(".", "/") + ".olean"
            if any((lib_dir / rel_olean).is_file() for lib_dir in extra_search):
                continue
            out_olean = tmp_dir / rel_olean
            out_olean.parent.mkdir(parents=True, exist_ok=True)
            comp = run_lean_direct(["-o", str(out_olean), str(dep_src)], lean_paths, stdlib_dir)
            require(
                comp.returncode == 0,
                f"L1 prereq compile failed for {dep_mod} ({dep_src}):\nSTDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}",
            )

        for mod_name, rel_src in MODULES:
            src_path = HERE / rel_src
            out_olean = tmp_dir / (mod_name.replace(".", "/") + ".olean")
            out_olean.parent.mkdir(parents=True, exist_ok=True)
            comp = run_lean_direct(
                ["-DwarningAsError=true", "-o", str(out_olean), str(src_path)],
                lean_paths,
                stdlib_dir,
            )
            require(
                comp.returncode == 0,
                f"Compile failed for {rel_src}:\nSTDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}",
            )
            require(
                "warning:" not in (comp.stdout + comp.stderr).lower(),
                f"Unexpected Lean warning in {rel_src}:\n{comp.stdout}\n{comp.stderr}",
            )

        mod_list_lean = ", ".join(f"`{m}" for m, _ in MODULES)
        audit_driver = tmp_dir / "I2891011EnvAudit.lean"
        audit_driver.write_text(
            f"""import Lean.Elab.Command
import Lean.Elab.Term
import Lean.Meta.Basic
import Lean.Util.CollectAxioms
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import RemainingFormalClosures

open Lean Elab Command Meta in
#eval show CommandElabM Unit from do
  let rec countHeadForalls : Expr → Nat
    | .forallE _ _ b _ => countHeadForalls b + 1
    | _ => 0
  let env ← getEnv
  let mut nameToIdx : Lean.NameMap Nat := {{}}
  for i in [:env.header.moduleNames.size] do
    if hi : i < env.header.moduleNames.size then
      nameToIdx := nameToIdx.insert (env.header.moduleNames[i]'hi) i
  for modName in [{mod_list_lean}] do
    let some idx := env.getModuleIdx? modName | throwError s!"missing module {{modName}}"
    if h : idx.toNat < env.header.moduleData.size then
      for imp in (env.header.moduleData[idx.toNat]'h).imports do
        IO.println s!"AUDIT_IMPORT\\t{{modName}}\\t{{imp.module}}"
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
                  IO.println s!"AUDIT_TRANS_IMPORT\\t{{modName}}\\t{{imp.module}}"
                  queue := ni :: queue
            else
              IO.println s!"AUDIT_TRANS_IMPORT\\t{{modName}}\\t{{imp.module}}"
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
              let typeArgsCount := countHeadForalls info.type
              lambdaTelescope info.value fun args body => do
                for i in [:Nat.min typeArgsCount args.size] do
                  if hi : i < args.size then
                    let arg := args[i]'hi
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
        IO.println s!"AUDIT_CONST\\t{{modName}}\\t{{kind}}\\t{{name}}\\t{{dr.isSome}}\\t{{parentIsInduct}}\\t{{isExt}}\\t{{isImpl}}\\t{{isUns}}\\t{{axStr}}"
""",
            encoding="utf-8",
        )
        proc = run_lean_direct([str(audit_driver)], lean_paths, stdlib_dir)
        require(
            proc.returncode == 0,
            f"Lean full-env audit failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
        )

        per_mod: dict[str, dict] = {
            m: {
                "file": f"remaining-formal-closures/{rel}",
                "sha256": sha256_file(HERE / rel),
                "layer": "L1",
                "layer_role": "L1-zero-axiom-core",
                "axiom_policy": "zero-axiom-all-constants (Init-only L1, strictly [] across every authored and compiler constant; zero transitive Mathlib)",
                "header_imports": [],
                "transitive_imports": set(),
                "authored_theorems": {},
                "authored_defs": {},
                "compiler_helpers": {},
                "total_env_constants": 0,
            }
            for m, rel in MODULES
        }

        for line in proc.stdout.splitlines():
            if line.startswith("AUDIT_IMPORT\t"):
                _, mod_name, imp_mod = line.split("\t", 2)
                per_mod[mod_name]["header_imports"].append(imp_mod.strip())
                continue
            if line.startswith("AUDIT_TRANS_IMPORT\t"):
                _, mod_name, imp_mod = line.split("\t", 2)
                imp_clean = imp_mod.strip()
                per_mod[mod_name]["transitive_imports"].add(imp_clean)
                for bad in FORBIDDEN_TRANSITIVE_PREFIXES:
                    require(
                        not (imp_clean == bad or imp_clean.startswith(bad + ".")),
                        f"Kernel-reported forbidden transitive import {imp_clean!r} in {mod_name}",
                    )
                continue
            if not line.startswith("AUDIT_CONST\t"):
                continue
            parts = line.split("\t")
            require(len(parts) == 10, f"Malformed AUDIT_CONST line: {line!r}")
            _, mod_name, kind, name, has_dr_str, pind_str, is_ext_str, is_impl_str, is_uns_str, ax_str = parts
            info = per_mod[mod_name]
            info["total_env_constants"] += 1
            require(is_ext_str != "true", f"Forbidden @[extern] constant {name} in {mod_name}")
            require(is_impl_str != "true", f"Forbidden @[implemented_by] constant {name} in {mod_name}")
            require(is_uns_str != "true", f"Forbidden unsafe constant {name} in {mod_name}")
            require(kind not in ("axiom", "opaque"), f"Forbidden {kind} declaration {name} in {mod_name}")
            require(
                "firewall" not in name.lower(),
                f"Gate 3c forbidden 'firewall' in kernel constant {name} in {mod_name}",
            )
            axs = sorted([a for a in ax_str.split(",") if a])
            has_dr = has_dr_str == "true"
            parent_is_induct = pind_str == "true"
            if is_compiler_helper(name, kind, has_dr, parent_is_induct):
                extra = set(axs) - {"propext"}
                require(not extra, f"Disallowed axioms {sorted(extra)} on compiler helper {name} in {mod_name}")
                info["compiler_helpers"][name] = axs
            else:
                if axs:
                    info.setdefault("bad_axioms", []).append((kind, name, axs))
                if kind == "theorem":
                    info["authored_theorems"][name] = axs
                else:
                    info["authored_defs"][name] = axs

        bad_ax_all = [
            (m, item)
            for m, info in per_mod.items()
            for item in info.get("bad_axioms", [])
        ]
        require(
            not bad_ax_all,
            f"Disallowed axioms on authored declarations (expected []): {bad_ax_all[:20]}",
        )

        out: dict[str, dict] = {}
        for mod_name, _ in MODULES:
            info = per_mod[mod_name]
            missing = EXPECTED_THEOREMS[mod_name] - set(info["authored_theorems"].keys())
            require(not missing, f"Expected theorems missing from {mod_name}: {sorted(missing)}")
            out[mod_name] = {
                "file": info["file"],
                "sha256": info["sha256"],
                "layer": info["layer"],
                "layer_role": info["layer_role"],
                "axiom_policy": "zero-axiom-authored (Init-only L1; zero transitive Mathlib; compiler helpers at most propext)",
                "header_imports": sorted(info["header_imports"]),
                "transitive_import_count": len(info["transitive_imports"]),
                "total_env_constants": info["total_env_constants"],
                "authored_theorem_count": len(info["authored_theorems"]),
                "authored_def_and_type_count": len(info["authored_defs"]),
                "compiler_helper_count": len(info["compiler_helpers"]),
                "authored_theorems": dict(sorted(info["authored_theorems"].items())),
                "authored_defs": dict(sorted(info["authored_defs"].items())),
                "authored_union_axioms": [],
                "compiler_helpers_with_axioms": dict(sorted((k, v) for k, v in info["compiler_helpers"].items() if v)),
            }
        return out


def check_frozen_and_hotspots_untouched() -> list[str]:
    proc_wt = subprocess.run(
        ["git", "status", "--porcelain"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc_wt.returncode == 0, f"git status failed: {proc_wt.stderr}")
    changed: set[str] = set()
    for line in proc_wt.stdout.splitlines():
        if len(line) >= 4:
            payload = line[3:].strip()
            if " -> " in payload:
                old_p, new_p = payload.split(" -> ", 1)
                changed.add(old_p.strip())
                changed.add(new_p.strip())
            else:
                changed.add(payload)
    violations = [
        p
        for p in sorted(changed)
        if any(p == bad or p.startswith(bad) for bad in FROZEN_OR_HOTSPOT_PATHS)
    ]
    require(not violations, f"Frozen or global-hotspot paths modified: {violations}")
    standalone_lake = HERE / "lakefile.toml"
    require(not standalone_lake.exists(), f"Forbidden standalone lakefile.toml exists at {standalone_lake}")
    return sorted(changed)


def run_tampers(force_static_only: bool = False) -> bool:
    tamper_script = HERE / "test_remaining_formal_closures_tampers.py"
    require(tamper_script.exists(), f"Missing tamper suite {tamper_script}")
    env = dict(os.environ)
    if force_static_only:
        env["EXACT_LEAN"] = "0"
    else:
        env.pop("EXACT_LEAN", None)
        env["LEAN_NUM_THREADS"] = "1"
        env["BECOMING_LEAN_THREADS"] = "1"
        env["BECOMING_LEAN_SLOTS"] = "1"
        env["BECOMING_JOBS"] = "1"
    proc = subprocess.run(
        [sys.executable, "-B", "-O", "-W", "error", "-m", "unittest", tamper_script.stem, "-v"],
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


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--with-tampers", action="store_true", help="Run negative tamper suite (default on)")
    ap.add_argument("--skip-tampers", action="store_true", help="Skip tamper execution")
    ap.add_argument("--check-only", action="store_true", help="Verify against committed receipt without rewriting UTC")
    ap.add_argument("--static-only", action="store_true", help="Run lexical/import/anti-drift scans + tampers without Lean")
    args = ap.parse_args()

    check_python_hygiene()
    check_frozen_and_hotspots_untouched()

    lean_files: list[tuple[str, str]] = []
    source_sha256: dict[str, str] = {}
    for mod_name, rel_src in MODULES:
        src_path = HERE / rel_src
        require(src_path.exists(), f"Missing module source {src_path}")
        scan_source(src_path, mod_name)
        lean_files.append((f"remaining-formal-closures/{rel_src}", src_path.read_text(encoding="utf-8")))
        source_sha256[mod_name] = sha256_file(src_path)

    counts = check_anti_drift_on_package(lean_files)

    if args.static_only or os.environ.get("EXACT_LEAN") == "0":
        tampers_ok = False if args.skip_tampers else run_tampers(force_static_only=True)
        print(json.dumps({
            "mode": "static-only",
            "status": "passed",
            "python_optimize": not __debug__,
            "tampers_checked": tampers_ok,
            "theorem_count": counts["theorems"],
            "declaration_count": counts["declarations"],
            "source_sha256": source_sha256,
            "exact_lean": 0,
        }, ensure_ascii=False, indent=2))
        return 0

    modules_audit = build_and_audit_all()
    tampers_ok = False if args.skip_tampers else run_tampers(force_static_only=False)

    source_paths = {m: f"remaining-formal-closures/{rel}" for m, rel in MODULES}
    total_theorems = sum(info["authored_theorem_count"] for info in modules_audit.values())
    total_decls = sum(
        info["authored_theorem_count"] + info["authored_def_and_type_count"]
        for info in modules_audit.values()
    )
    total_consts = sum(info["total_env_constants"] for info in modules_audit.values())

    if args.check_only:
        require(RECEIPT_FILE.exists(), f"--check-only requires existing receipt {RECEIPT_FILE}")
        committed = json.loads(RECEIPT_FILE.read_text(encoding="utf-8"))
        require(committed.get("status") == "passed", "Committed receipt status != passed")
        require(committed.get("tampers_checked") is True, "Committed receipt tampers_checked != True")
        require(committed.get("scope") == SCOPE, "Committed receipt scope differs from checker SCOPE")
        require(committed.get("source_sha256") == source_sha256, "Committed receipt source_sha256 differs from live sources")
        require(committed.get("modules") == modules_audit, "Committed receipt modules differ from live kernel audit")
        require(HOME_PATH_NEEDLE not in json.dumps(committed), "Absolute home path found in committed receipt")
        print(json.dumps({
            "mode": "check-only",
            "status": "passed",
            "python_optimize": not __debug__,
            "tampers_checked": tampers_ok,
            "authored_theorems": total_theorems,
            "authored_declarations": total_decls,
            "total_env_constants": total_consts,
            "authored_axioms": [],
            "receipt_preserved": True,
        }, ensure_ascii=False, indent=2))
        return 0

    receipt = {
        "schema_version": 3,
        "package": PACKAGE,
        "bridge_module": PACKAGE,
        "row": "I2891011",
        "status": "passed",
        "python_optimize": not __debug__,
        "toolchain": TOOLCHAIN,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "frozen_and_hotspots_untouched": True,
        "tampers_checked": tampers_ok,
        "scope": SCOPE,
        "source_paths": source_paths,
        "source_sha256": source_sha256,
        "modules": modules_audit,
        "authored_theorems": total_theorems,
        "authored_declarations": total_decls,
        "total_env_constants": total_consts,
        "authored_axioms": [],
    }
    receipt_text = json.dumps(receipt, ensure_ascii=False, indent=2) + "\n"
    require(HOME_PATH_NEEDLE not in receipt_text, "Absolute home path found in generated receipt")
    RECEIPT_FILE.write_text(receipt_text, encoding="utf-8")
    print(json.dumps({
        "mode": "write-receipt",
        "status": receipt["status"],
        "python_optimize": receipt["python_optimize"],
        "tampers_checked": receipt["tampers_checked"],
        "authored_theorems": total_theorems,
        "authored_declarations": total_decls,
        "total_env_constants": total_consts,
        "authored_axioms": [],
        "receipt_sha256": sha256_file(RECEIPT_FILE),
        "receipt": "remaining-formal-closures/remaining-formal-closures-verification.json",
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
