#!/usr/bin/env python3
"""Hardened `-B -O`-safe verifier for `ExchangeLawRepresentation` (`Row EXR1`, 8 L1 `0`-axiom `Init`-only modules).

Zero bare `assert` statements; every invariant uses `require(...)`.
Enforces without touching `Becoming.*`, `FOUNDATION-FREEZE-v1.json`, `08-METHOD.md`,
`records/`, `regions.json`, `tests.json`, or global generated hotspots:
1. Stateful lexical comment, string, & char-literal stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`, `'...'`).
2. Forbidden-token, `MARKET_WORDS`, literal home-path, strict import allowlist, and Gate 2/3a/3b/3c/4
   scanner across all 8 `ExchangeLawRepresentation` modules.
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
6. Execution of `test_exchange_law_representation_tampers.py` under `-B -O` (`--with-tampers` / default,
   skipped only when `--skip-tampers` is given), plus `--static-only` and `--check-only` modes.

## Limitations & Failure Walls (Rule 2)
Static scans, Lean kernel compilation, and 0-axiom verification confirm formal syntactic and
kernel validity inside the `ExchangeLaw`, `World`, `DyadicPos`, `RelationalUnfolding`, and
`ScaleTwin` models only. They never prove empirical correspondence with real systems (Rule 2),
never derive ontological relational constitution from formal representation alone, never certify
eternal local exchange or causal-order invariance from finite prefixes (`验 ⊭`,
`NEVER_CERTIFIED_BY_FINITE_LOGS`), and never derive normative orientation from pure dynamical
laws (`独 ⊭`, `ParamIndep.cannot_entail`).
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
PACKAGE = "ExchangeLawRepresentation"
RECEIPT_FILE = HERE / "exchange-law-representation-verification.json"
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
    ("ExchangeLawRepresentation.LocalExchangeCharacterization", "ExchangeLawRepresentation/LocalExchangeCharacterization.lean"),
    ("ExchangeLawRepresentation.RepresentationObstructionWalls", "ExchangeLawRepresentation/RepresentationObstructionWalls.lean"),
    ("ExchangeLawRepresentation.GeneralizedUnfoldingSpine", "ExchangeLawRepresentation/GeneralizedUnfoldingSpine.lean"),
    ("ExchangeLawRepresentation.GrammarLiftingBoundary", "ExchangeLawRepresentation/GrammarLiftingBoundary.lean"),
    ("ExchangeLawRepresentation.OrderedScaleLifting", "ExchangeLawRepresentation/OrderedScaleLifting.lean"),
    ("ExchangeLawRepresentation.CausalConeSelectionBarrier", "ExchangeLawRepresentation/CausalConeSelectionBarrier.lean"),
    ("ExchangeLawRepresentation.AdjointLiftTower", "ExchangeLawRepresentation/AdjointLiftTower.lean"),
    ("ExchangeLawRepresentation", "ExchangeLawRepresentation.lean"),
)

ALLOWED_IMPORTS: dict[str, frozenset[str]] = {
    "ExchangeLawRepresentation.LocalExchangeCharacterization": frozenset({
        "Becoming.World",
        "Becoming.Reading",
        "Becoming.OverExchange",
        "Becoming.ExchangePremises",
        "Becoming.Runs",
        "Becoming.Kernel.Modal",
        "Becoming.FinitePrefixFirewall",
        "Becoming.EvaluativeIndependence",
    }),
    "ExchangeLawRepresentation.RepresentationObstructionWalls": frozenset({
        "Becoming.World",
        "Becoming.Reading",
        "Becoming.OverExchange",
        "Becoming.ExchangePremises",
        "Becoming.Kernel.Modal",
        "Becoming.Kernel.DissipativeOpen",
        "Becoming.Kernel.Diagonal",
        "Becoming.FinitePrefixFirewall",
        "Becoming.EvaluativeIndependence",
        "ExchangeLawRepresentation.LocalExchangeCharacterization",
    }),
    "ExchangeLawRepresentation.GeneralizedUnfoldingSpine": frozenset({
        "Becoming.Grammar",
        "Becoming.GrammarLaws",
        "Becoming.Kernel.Modal",
        "Becoming.Kernel.DissipativeOpen",
        "Becoming.World",
        "Becoming.OverExchange",
        "ExchangeLawRepresentation.LocalExchangeCharacterization",
        "ExchangeLawRepresentation.RepresentationObstructionWalls",
    }),
    "ExchangeLawRepresentation.GrammarLiftingBoundary": frozenset({
        "Becoming.Grammar",
        "Becoming.GrammarLaws",
        "Becoming.World",
        "Becoming.RootForms",
        "Becoming.UnreadStandings",
        "Becoming.Kernel.Modal",
        "Becoming.Kernel.DissipativeOpen",
        "Becoming.FinitePrefixFirewall",
        "Becoming.EvaluativeIndependence",
        "ExchangeLawRepresentation.GeneralizedUnfoldingSpine",
    }),
    "ExchangeLawRepresentation.OrderedScaleLifting": frozenset({
        "Becoming.Kernel.Modal",
        "Becoming.Kernel.DissipativeOpen",
        "Becoming.FinitePrefixFirewall",
        "Becoming.EvaluativeIndependence",
        "Becoming.World",
        "Becoming.Reading",
        "Becoming.OverExchange",
        "Becoming.Transmission",
        "Becoming.Counterfactual",
        "Becoming.Frontier",
        "Becoming.Optimum",
        "Becoming.RegimeMargin",
        "ExchangeLawRepresentation.LocalExchangeCharacterization",
        "ExchangeLawRepresentation.RepresentationObstructionWalls",
        "ExchangeLawRepresentation.GeneralizedUnfoldingSpine",
        "ExchangeLawRepresentation.GrammarLiftingBoundary",
    }),
    "ExchangeLawRepresentation.CausalConeSelectionBarrier": frozenset({
        "Becoming.Kernel.Modal",
        "Becoming.Kernel.DissipativeOpen",
        "Becoming.FinitePrefixFirewall",
        "Becoming.EvaluativeIndependence",
        "Becoming.World",
        "Becoming.Testing",
        "Becoming.Selection",
        "Becoming.SelectionGap",
        "Becoming.Observation",
        "Becoming.Counterfactual",
        "ExchangeLawRepresentation.LocalExchangeCharacterization",
        "ExchangeLawRepresentation.RepresentationObstructionWalls",
        "ExchangeLawRepresentation.GeneralizedUnfoldingSpine",
        "ExchangeLawRepresentation.GrammarLiftingBoundary",
    }),
    "ExchangeLawRepresentation.AdjointLiftTower": frozenset({
        "Becoming.Kernel.Modal",
        "Becoming.Kernel.DissipativeOpen",
        "Becoming.Kernel.Diagonal",
        "Becoming.FinitePrefixFirewall",
        "Becoming.EvaluativeIndependence",
        "ExchangeLawRepresentation.GeneralizedUnfoldingSpine",
        "ExchangeLawRepresentation.GrammarLiftingBoundary",
    }),
    "ExchangeLawRepresentation": frozenset({
        "Becoming.Kernel.Modal",
        "Becoming.FinitePrefixFirewall",
        "Becoming.EvaluativeIndependence",
        "ExchangeLawRepresentation.LocalExchangeCharacterization",
        "ExchangeLawRepresentation.RepresentationObstructionWalls",
        "ExchangeLawRepresentation.GeneralizedUnfoldingSpine",
        "ExchangeLawRepresentation.GrammarLiftingBoundary",
        "ExchangeLawRepresentation.OrderedScaleLifting",
        "ExchangeLawRepresentation.CausalConeSelectionBarrier",
        "ExchangeLawRepresentation.AdjointLiftTower",
    }),
}

EXPECTED_THEOREMS: dict[str, frozenset[str]] = {
    "ExchangeLawRepresentation.LocalExchangeCharacterization": frozenset({
        "ExchangeLawRepresentation.LocalExchangeCharacterization.worldToExchangeLaw_nonanticipating",
        "ExchangeLawRepresentation.LocalExchangeCharacterization.balanced_world_exact_exchangeLaw_representation",
        "ExchangeLawRepresentation.LocalExchangeCharacterization.any_world_admits_open_exchangeLaw_with_rest",
        "ExchangeLawRepresentation.LocalExchangeCharacterization.closed_step_exchange_iff_total_conserved",
        "ExchangeLawRepresentation.LocalExchangeCharacterization.dissipative_step_exchange_iff_total_le",
        "ExchangeLawRepresentation.LocalExchangeCharacterization.closed_and_dissipative_step_fail_on_net_gain",
        "ExchangeLawRepresentation.LocalExchangeCharacterization.exchangeLaw_local_through_obs_iff_fiber_closed",
        "ExchangeLawRepresentation.LocalExchangeCharacterization.fiber_split_refutes_exchangeLaw_through",
        "ExchangeLawRepresentation.LocalExchangeCharacterization.course_history_cannot_fix_exchangeLaw",
    }),
    "ExchangeLawRepresentation.RepresentationObstructionWalls": frozenset({
        "ExchangeLawRepresentation.RepresentationObstructionWalls.unbounded_simultaneous_takers_no_finite_present",
        "ExchangeLawRepresentation.RepresentationObstructionWalls.no_fixed_causal_order_realizes_switch",
        "ExchangeLawRepresentation.RepresentationObstructionWalls.future_boundary_constraint_refutes_nonanticipating",
        "ExchangeLawRepresentation.RepresentationObstructionWalls.halvingChain_strict_desc",
        "ExchangeLawRepresentation.RepresentationObstructionWalls.no_strict_order_embedding_dyadic_to_nat",
        "ExchangeLawRepresentation.RepresentationObstructionWalls.contextual_exchange_no_global_factorization",
        "ExchangeLawRepresentation.RepresentationObstructionWalls.diagonal_unfolding_escapes_fixed_enumeration",
    }),
    "ExchangeLawRepresentation.GeneralizedUnfoldingSpine": frozenset({
        "ExchangeLawRepresentation.GeneralizedUnfoldingSpine.unfolding_exact_summary_iff_fiber_closed",
        "ExchangeLawRepresentation.GeneralizedUnfoldingSpine.unfolding_fiber_split_refutes_cert",
        "ExchangeLawRepresentation.GeneralizedUnfoldingSpine.unfolding_gfp_viability_iff_closed_invariant",
        "ExchangeLawRepresentation.GeneralizedUnfoldingSpine.dyadicOrderedScale_rightCancellative",
        "ExchangeLawRepresentation.GeneralizedUnfoldingSpine.orderedScale_unfolding_sublevel_invariant",
        "ExchangeLawRepresentation.GeneralizedUnfoldingSpine.dyadicHalving_sublevel_closed",
        "ExchangeLawRepresentation.GeneralizedUnfoldingSpine.exchangeLaw_embeds_into_relationalUnfolding",
        "ExchangeLawRepresentation.GeneralizedUnfoldingSpine.obstruction_witnesses_inhabit_relationalUnfolding",
    }),
    "ExchangeLawRepresentation.GrammarLiftingBoundary": frozenset({
        "ExchangeLawRepresentation.GrammarLiftingBoundary.world_predicate_factors_through_skeleton_iff_closed",
        "ExchangeLawRepresentation.GrammarLiftingBoundary.scale_twins_identical_relational_skeleton",
        "ExchangeLawRepresentation.GrammarLiftingBoundary.no_pure_relational_cert_decides_arithmetic_world_laws",
        "ExchangeLawRepresentation.GrammarLiftingBoundary.relational_skeleton_alone_insufficient",
        "ExchangeLawRepresentation.GrammarLiftingBoundary.scale_ledger_alone_insufficient",
        "ExchangeLawRepresentation.GrammarLiftingBoundary.finite_prefix_cannot_certify_local_exchange",
        "ExchangeLawRepresentation.GrammarLiftingBoundary.finite_prefix_cannot_certify_causal_order",
        "ExchangeLawRepresentation.GrammarLiftingBoundary.exchange_representation_cannot_entail_normative",
        "ExchangeLawRepresentation.GrammarLiftingBoundary.relational_unfolding_cannot_entail_unrestricted",
    }),
    "ExchangeLawRepresentation.OrderedScaleLifting": frozenset({
        "ExchangeLawRepresentation.OrderedScaleLifting.dyadicOrderedScale_interchange",
        "ExchangeLawRepresentation.OrderedScaleLifting.scale_drawdown_margin_le",
        "ExchangeLawRepresentation.OrderedScaleLifting.scale_excess_draw_margin",
        "ExchangeLawRepresentation.OrderedScaleLifting.scale_sublevel_closed_gfp",
        "ExchangeLawRepresentation.OrderedScaleLifting.scale_optimum_least_of_room",
        "ExchangeLawRepresentation.OrderedScaleLifting.scale_optimum_broken_iff",
        "ExchangeLawRepresentation.OrderedScaleLifting.scale_mutual_beyond_drain_le",
        "ExchangeLawRepresentation.OrderedScaleLifting.scale_falls_at_most",
        "ExchangeLawRepresentation.OrderedScaleLifting.scale_falls_within",
        "ExchangeLawRepresentation.OrderedScaleLifting.nat_archimedean_threshold_drain",
        "ExchangeLawRepresentation.OrderedScaleLifting.dyadic_zeno_scale_free_invariance",
        "ExchangeLawRepresentation.OrderedScaleLifting.dyadic_halving_escapes_fixed_quantum",
        "ExchangeLawRepresentation.OrderedScaleLifting.withRest_no_new_dependence",
        "ExchangeLawRepresentation.OrderedScaleLifting.readOffExchange_no_new_dependence",
        "ExchangeLawRepresentation.OrderedScaleLifting.exchangeLaw_no_new_dependence",
        "ExchangeLawRepresentation.OrderedScaleLifting.withAct_optimum_beyond",
        "ExchangeLawRepresentation.OrderedScaleLifting.withAct_mutual_beyond",
        "ExchangeLawRepresentation.OrderedScaleLifting.withAct_course_lost_iff",
        "ExchangeLawRepresentation.OrderedScaleLifting.scale_prefix_noncertification",
        "ExchangeLawRepresentation.OrderedScaleLifting.scale_dynamics_cannot_entail_normative",
    }),
    "ExchangeLawRepresentation.CausalConeSelectionBarrier": frozenset({
        "ExchangeLawRepresentation.CausalConeSelectionBarrier.causalCone_backward_closed",
        "ExchangeLawRepresentation.CausalConeSelectionBarrier.causalCone_forward_closed",
        "ExchangeLawRepresentation.CausalConeSelectionBarrier.cone_agree_modal_closed",
        "ExchangeLawRepresentation.CausalConeSelectionBarrier.cone_unselected_beyond_coupling",
        "ExchangeLawRepresentation.CausalConeSelectionBarrier.cone_unexcluded_beyond_coupling",
        "ExchangeLawRepresentation.CausalConeSelectionBarrier.cone_apart_only_downstream",
        "ExchangeLawRepresentation.CausalConeSelectionBarrier.cone_act_courses_unselected",
        "ExchangeLawRepresentation.CausalConeSelectionBarrier.withinCoupling_iff_causalCone",
        "ExchangeLawRepresentation.CausalConeSelectionBarrier.flow_cone_unselected_and_unexcluded",
        "ExchangeLawRepresentation.CausalConeSelectionBarrier.wall1_inf_simultaneous_cone_blindness",
        "ExchangeLawRepresentation.CausalConeSelectionBarrier.wall2_indefinite_switch_cone_invariance",
        "ExchangeLawRepresentation.CausalConeSelectionBarrier.wall4_dense_dyadic_cone_blindness",
        "ExchangeLawRepresentation.CausalConeSelectionBarrier.wall5_specker_contextual_cone_invariance",
        "ExchangeLawRepresentation.CausalConeSelectionBarrier.causal_cone_prefix_noncertification",
        "ExchangeLawRepresentation.CausalConeSelectionBarrier.causal_cone_dynamics_cannot_entail_normative",
    }),
    "ExchangeLawRepresentation.AdjointLiftTower": frozenset({
        "ExchangeLawRepresentation.AdjointLiftTower.adjoint_lift_pullback_adjunction",
        "ExchangeLawRepresentation.AdjointLiftTower.adjoint_lift_breaks_base_fiberSplit",
        "ExchangeLawRepresentation.AdjointLiftTower.backProjectedGuard_breaks_base_fiberSplit",
        "ExchangeLawRepresentation.AdjointLiftTower.adjoint_lift_restores_exact_viability_cert",
        "ExchangeLawRepresentation.AdjointLiftTower.dissipative_adjoint_lift_sublevel_closed",
        "ExchangeLawRepresentation.AdjointLiftTower.scaleTwin_adjoint_lift_breaks_blindness",
        "ExchangeLawRepresentation.AdjointLiftTower.liftTower_refines_fibers",
        "ExchangeLawRepresentation.AdjointLiftTower.liftTower_preserves_closed",
        "ExchangeLawRepresentation.AdjointLiftTower.liftTower_monotone_distinguishing_power",
        "ExchangeLawRepresentation.AdjointLiftTower.liftTower_strictly_gains_separation",
        "ExchangeLawRepresentation.AdjointLiftTower.diagTower_never_closes",
        "ExchangeLawRepresentation.AdjointLiftTower.uncoupled_lift_preserves_fiberSplit_wall",
        "ExchangeLawRepresentation.AdjointLiftTower.uncoupled_vs_coupled_scaleTwin_contrast",
        "ExchangeLawRepresentation.AdjointLiftTower.finite_prefix_cannot_certify_lift_completeness",
        "ExchangeLawRepresentation.AdjointLiftTower.finite_prefix_cannot_certify_tower_stationarity",
        "ExchangeLawRepresentation.AdjointLiftTower.adjoint_lift_cannot_entail_normative",
    }),
    "ExchangeLawRepresentation": frozenset({
        "ExchangeLawRepresentation.exchangeLawRepresentationMasterWitness_holds",
        "ExchangeLawRepresentation.exchange_law_representation_dual_boundaries",
    }),
}

FROZEN_OR_HOTSPOT_PATHS = (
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
    "Formal Theory (`理 ⊢`) strictly 0-axiom (`[]`) Init-only L1 Lean 4 package for Row `EXR1` "
    "(`ExchangeLawRepresentation`: LocalExchangeCharacterization, RepresentationObstructionWalls, "
    "GeneralizedUnfoldingSpine, GrammarLiftingBoundary, OrderedScaleLifting, "
    "CausalConeSelectionBarrier, AdjointLiftTower, and root ExchangeLawRepresentation.lean), "
    "resolving `08-METHOD.md` Item 1's exact `World ↔ ExchangeLaw` slice, 6 constructive obstruction walls, "
    "`RelationalUnfolding` generalization below `ExchangeLaw`, `ScaleTwin` arithmetic irreducibility, "
    "scale-polymorphic drawdown/Optimum/RegimeMargin lifts with scale-free vs Archimedean separation, "
    "K3 arbitrary-`ExchangeLaw` lifts (`no_new_dependence`, `withAct`), `RelationalUnfolding.edge` "
    "causal-cone selection barriers across Walls 1, 2, 4, and 5, "
    "and constructive P4 Adjoint-Lift Tower breaking base blindness. "
    "Disjoint from `Becoming.*` Core, `RemainingFormalClosures`, `records/`, `tests.json`, and sibling sessions. "
    "Limitations & failure walls (Rule 2): empirical correspondence with real systems is outside the proof; "
    "finite prefixes never certify eternal local exchange, causal-order invariance, or lift completeness (`验 ⊭`); "
    "pure dynamical representations and adjoint lifts never entail normative orientation (`独 ⊭`)."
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
        if mod_name == "ExchangeLawRepresentation.AdjointLiftTower":
            short_decl = clean_decl.rsplit(".", 1)[-1]
            require(
                short_decl not in ("FiberSplit", "ParamIndep") and not short_decl.startswith("FinitePrefix"),
                f"Duplicate forbidden declaration {clean_decl!r} in {path.name}",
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

    root_text = (HERE / "ExchangeLawRepresentation.lean").read_text(encoding="utf-8")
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


def _direct_l1_deps() -> list[tuple[str, Path]]:
    direct_l1_roots = sorted({
        imp
        for imps in ALLOWED_IMPORTS.values()
        for imp in imps
        if not imp.startswith(PACKAGE)
    })
    return _topological_l1_deps(direct_l1_roots)


def _lib_dir_complete_and_fresh(lib_dir: Path, l1_deps: list[tuple[str, Path]]) -> bool:
    for dep_mod, dep_src in l1_deps:
        olean = lib_dir / (dep_mod.replace(".", "/") + ".olean")
        if not olean.is_file():
            return False
        if olean.stat().st_mtime < dep_src.stat().st_mtime:
            return False
    return True


def _lake_lib_search_dirs(l1_deps: list[tuple[str, Path]] | None = None) -> list[Path]:
    """Return prebuilt lib dirs only when every required L1 `.olean` exists and is at least as new as its source."""
    deps = _direct_l1_deps() if l1_deps is None else l1_deps
    dirs: list[Path] = []
    local_lib = LEAN_ROOT / ".lake" / "build" / "lib" / "lean"
    if local_lib.is_dir() and _lib_dir_complete_and_fresh(local_lib, deps):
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
        if common_lib.is_dir() and common_lib not in dirs and _lib_dir_complete_and_fresh(common_lib, deps):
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
    l1_deps = _direct_l1_deps()
    extra_search = _lake_lib_search_dirs(l1_deps)

    with _light_lean_slot(), tempfile.TemporaryDirectory(prefix="_exr1_olean_", dir=str(HERE)) as td:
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
        audit_driver = tmp_dir / "Exr1EnvAudit.lean"
        audit_driver.write_text(
            f"""import Lean.Elab.Command
import Lean.Elab.Term
import Lean.Meta.Basic
import Lean.Util.CollectAxioms
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import ExchangeLawRepresentation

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
                "file": f"exchange-law-representation/{rel}",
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


def _parse_porcelain_paths(stdout: str) -> list[str]:
    out: list[str] = []
    for line in stdout.splitlines():
        if len(line) >= 4:
            payload = line[3:].strip()
            if " -> " in payload:
                old_p, new_p = payload.split(" -> ", 1)
                out.append(old_p.strip())
                out.append(new_p.strip())
            else:
                out.append(payload)
    return out


def check_frozen_and_hotspots_untouched() -> list[str]:
    strict_paths = [p for p in FROZEN_OR_HOTSPOT_PATHS if p != "_process/architecture/generated-manifest.json"]
    proc_wt = subprocess.run(
        ["git", "status", "--porcelain", "--", *strict_paths],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc_wt.returncode == 0, f"git status failed: {proc_wt.stderr}")
    changed = set(_parse_porcelain_paths(proc_wt.stdout))
    proc_cached = subprocess.run(
        ["git", "diff", "--cached", "--name-only", "--", *FROZEN_OR_HOTSPOT_PATHS],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc_cached.returncode == 0, f"git diff --cached failed: {proc_cached.stderr}")
    for p in proc_cached.stdout.splitlines():
        if p.strip():
            changed.add(p.strip())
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
    tamper_script = HERE / "test_exchange_law_representation_tampers.py"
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
        lean_files.append((f"exchange-law-representation/{rel_src}", src_path.read_text(encoding="utf-8")))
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

    source_paths = {m: f"exchange-law-representation/{rel}" for m, rel in MODULES}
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
        "row": "EXR1",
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
        "receipt": "exchange-law-representation/exchange-law-representation-verification.json",
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
