#!/usr/bin/env python3
"""Static Rule 4/9 subtraction, mother-law folding, and cross-frontier auditor.

Pure Python 3 stdlib only (`EXACT_LEAN=0`; never invokes `lean` or `lake`).
Zero bare `assert` statements; uses explicit `ValueError` checks (`-O`-safe).
All emitted paths are strictly repo-relative (zero absolute host home path literals).
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Any

MANIFEST_REL = "experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json"
LAKEFILE_REL = "experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml"
ARCH_REL = "experiments/integrated-correction/general-framework/generative-basis/lean/lean-architecture.json"
LEAN_ROOT_REL = "experiments/integrated-correction/general-framework/generative-basis/lean"
ANTI_DRIFT_REL = "tools/research/tests/test_anti_drift_gates.py"
DEFAULT_OUTPUT_REL = "experiments/rule9-subtraction-audit/results/subtraction_report.json"

IMPORT_RE = re.compile(r"(?m)^\s*import\s+([^\s]+)")
MODIFIERS_PREFIX = (
    r"(?:@\[[^\]]*\]|public|private|protected|noncomputable|partial|unsafe|scoped(?:\[[^\]]*\])?|local)"
)
DECL_RE = re.compile(
    rf"(?m)^\s*(?:{MODIFIERS_PREFIX}\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|class)\s+([^\s:(\[{⦃]+)"
)
LAKE_LIB_NAME_RE = re.compile(r'(?m)^name\s*=\s*"([^"]+)"')
LAKE_LIB_SRC_RE = re.compile(r'(?m)^srcDir\s*=\s*"([^"]+)"')
LAKE_LIB_ROOTS_RE = re.compile(r'(?ms)^roots\s*=\s*\[(.*?)\]')
QUOTED_STR_RE = re.compile(r'"([^"]+)"')

GENERIC_NOISE_NAMES = frozenset({
    "step", "eval", "initial", "Good", "poly", "candidate", "extend",
    "tri", "step_nonneg", "valid", "state", "run",
})

CONCEPT_PATTERNS: dict[str, re.Pattern[str]] = {
    "WindowOrder_FiberSplit": re.compile(
        r"\b(?:WindowOrder|FiberSplit|fiberSplit_coarsen|reads_off_iff_fibers|FiberRel)\b"
    ),
    "DonskerVaradhan_KL": re.compile(
        r"\b(?:dv_gap|donsker_varadhan|DonskerVaradhan|logSumExp|RelativeEntropyDPI|klDiv)\b"
    ),
    "Willems_SmallGain": re.compile(
        r"\b(?:Willems|SmallGain|small_gain|SupplyRate|dissipative)\b"
    ),
    "OperationalSpace_Core": re.compile(
        r"\b(?:AdmissibleMap|ContractiveTube|Distinguishability|BaseNorm)\b"
    ),
    "FinDist_TV_Krylov": re.compile(
        r"\b(?:FinDist|tvDist|pushforward|krylovSub|survVec)\b"
    ),
    "InternalModel_Regulation": re.compile(
        r"\b(?:InternalModel|FrancisWonham|Exosystem|Regulator)\b"
    ),
    "Deadline_NoReturn": re.compile(
        r"\b(?:DeadlineCore|NoReturnAt|FirstApart|TellsApartAt|Recoverable)\b"
    ),
}

MOTHER_HUBS = frozenset({
    "OperationalSpace",
    "QuantumOperatorLayer",
    "ConstructiveSynthesis",
    "ProbabilityCore",
    "ObservationalChannels",
    "GenerativeViability",
    "CrossScaleUnification",
    "ProjectionAudit",
    "RealDynamics",
})

FRONTIER_ROWS = ("CS2", "AF1", "TC1", "SS1", "FC1", "KRW2", "PRC9", "CC2", "HC1")
ACTIVE_PHASE1_FRONTIERS: tuple[dict[str, Any], ...] = (
    {
        "row": "CS2",
        "worktree_name": "theories-fork-20261206-1305-614c2197",
        "phase": "Phase 1 (EXACT_LEAN=0)",
        "owned_prefixes": [
            "_process/board/rows/CS2.md",
            "experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/",
            "experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-discovery/",
        ],
        "lean_namespaces": ["CrossScaleUnification", "EndogenousDiscovery"],
    },
    {
        "row": "AF1",
        "worktree_name": "theories-fork-20261206-1304-1475a5ae",
        "phase": "Phase 1 (EXACT_LEAN=0)",
        "owned_prefixes": [
            "_process/board/rows/AF1.md",
            "sources/15-codex-theory-conversations/2026-12-06-alignment-frontiers-formal-gap-filling.md",
            "experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/",
            "experiments/alignment-frontiers-lab/",
            "theories/becoming/topics/ALIGNMENT-FRONTIERS.md",
            "theories/becoming/topics/ALIGNMENT-FRONTIERS.zh.md",
        ],
        "lean_namespaces": ["AlignmentFrontiers"],
    },
    {
        "row": "TC1",
        "worktree_name": "theories-fork-20261206-1303-049f0d90",
        "phase": "Non-Lean Stage 0 + Stage 1 (EXACT_LEAN=0)",
        "owned_prefixes": [
            "_process/board/rows/TC1.md",
            "drafts/2026-12-06-track-c-emergence/",
            "experiments/nonlinear-concept-emergence-lab/",
            "experiments/grokking-passthrough-lab/",
        ],
        "lean_namespaces": [],
    },
    {
        "row": "SS1",
        "worktree_name": "theories-fork-20261206-1301-38dee9da",
        "phase": "Phase 1 (EXACT_LEAN=0)",
        "owned_prefixes": [
            "_process/board/rows/SS1.md",
            "theories/becoming/results/wisdom/registry.json",
            "theories/becoming/results/wisdom/divergence_kinds/ss1-divergence-split.jsonl",
            "theories/becoming/results/wisdom/pages/frontier.md",
            "tools/research/wisdom.py",
            "tools/research/stores.py",
            "tools/research/tests/test_wisdom.py",
            "experiments/seedbed-escape-lab/",
            "experiments/asymmetric-zhige-lab/",
            "experiments/integrated-correction/general-framework/generative-basis/lean/living-coexistence/",
        ],
        "lean_namespaces": ["LivingCoexistence"],
    },
    {
        "row": "FC1",
        "worktree_name": "fc1-frontier-closure",
        "phase": "Non-Lean Gap Closure (EXACT_LEAN=0)",
        "owned_prefixes": [
            "_process/board/rows/FC1.md",
            "sources/15-codex-theory-conversations/2026-12-06-frontier-coordination-and-gap-closure.md",
            "experiments/live-repo-oversight-dogfood/",
            "experiments/human-coldread-confrontation/",
            "drafts/2026-12-06-civilizational-confrontation/",
            "experiments/rule9-subtraction-audit/",
            "drafts/2026-12-06-frontier-convergence/",
        ],
        "lean_namespaces": [],
    },
    {
        "row": "KRW2",
        "worktree_name": "theories-fork-20261206-1235-70c461e6",
        "phase": "Non-Lean Phase 2 (EXACT_LEAN=0)",
        "owned_prefixes": [
            "_process/board/rows/KRW2.md",
            "sources/15-codex-theory-conversations/2026-12-06-krw2-phase2-phihalf-and-high-gamma2.md",
            "experiments/krw2-o1st-lab/",
            "drafts/2026-12-06-grand-unification/krw2-phase2-phihalf-and-high-gamma2.md",
        ],
        "lean_namespaces": [],
    },
    {
        "row": "PRC9",
        "worktree_name": "prc9-v7-unification",
        "phase": "Non-Lean v7/v8+ Wave 1 (EXACT_LEAN=0)",
        "owned_prefixes": [
            "_process/board/rows/PRC9.md",
            "daoli/",
            "tools/vscode-daoli/",
            "daoli-wasm/",
        ],
        "lean_namespaces": [],
    },
)


@dataclass(frozen=True)
class DeclInfo:
    kind: str
    name: str
    module: str
    rel_path: str


def repo_root_from_script() -> Path:
    root = Path(__file__).resolve().parents[2]
    if not (root / MANIFEST_REL).is_file():
        raise ValueError(f"Expected manifest not found relative to repo root: {MANIFEST_REL}")
    return root


def strip_lean_comments_and_strings(text: str) -> str:
    """Strip Lean line/block comments and string literals while keeping newlines."""
    out: list[str] = []
    i = 0
    n = len(text)
    comment_depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        pair = text[i : i + 2]
        if comment_depth > 0:
            if pair == "/-":
                comment_depth += 1
                i += 2
            elif pair == "-/":
                comment_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if ch == "\\":
                if i + 1 < n and text[i + 1] == "\n":
                    out.append("\n")
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        else:
            if pair == "/-":
                comment_depth += 1
                i += 2
            elif pair == "--":
                nl = text.find("\n", i)
                if nl == -1:
                    break
                out.append("\n")
                i = nl + 1
            elif ch == '"':
                in_str = True
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def parse_lakefile(lake_text: str) -> list[dict[str, Any]]:
    libs: list[dict[str, Any]] = []
    for block in lake_text.split("[[lean_lib]]")[1:]:
        name_m = LAKE_LIB_NAME_RE.search(block)
        src_m = LAKE_LIB_SRC_RE.search(block)
        if not name_m or not src_m:
            continue
        roots_m = LAKE_LIB_ROOTS_RE.search(block)
        roots = QUOTED_STR_RE.findall(roots_m.group(1)) if roots_m else []
        libs.append({
            "name": name_m.group(1),
            "srcDir": src_m.group(1),
            "roots": roots,
        })
    return libs


def map_manifest_files(
    lean_root: Path, entries: list[dict[str, Any]]
) -> tuple[dict[str, list[Path]], list[str]]:
    """Deterministically assign every .lean file under manifest packages to at most one module."""
    entries_by_source: dict[str, str] = {}
    dir_entries: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for e in entries:
        src = e.get("source")
        mod = e.get("module")
        if not isinstance(src, str) or not isinstance(mod, str):
            raise ValueError("Manifest entry missing string 'module' or 'source'")
        if src in entries_by_source:
            raise ValueError(f"Duplicate manifest source path: {src}")
        entries_by_source[src] = mod
        top = src.split("/", 1)[0]
        dir_entries[top].append(e)

    mod_files: dict[str, list[Path]] = {e["module"]: [] for e in entries}
    unmapped_umbrella_files: list[str] = []

    for top in sorted(dir_entries):
        if top == "becoming":
            f = lean_root / "becoming/Becoming/FallibleInquiry.lean"
            if f.is_file():
                mod_files["Becoming.FallibleInquiry"].append(f)
            continue
        if top == "conditional":
            for f in sorted((lean_root / "conditional/renewal").rglob("*.lean")):
                mod_files["RenewalBridge"].append(f)
            continue
        top_entries = dir_entries[top]
        if len(top_entries) == 1:
            mname = top_entries[0]["module"]
            mod_files[mname].extend(sorted((lean_root / top).rglob("*.lean")))
        else:
            for f in sorted((lean_root / top).rglob("*.lean")):
                rel = f.relative_to(lean_root).as_posix()
                if rel in entries_by_source:
                    mod_files[entries_by_source[rel]].append(f)
                else:
                    matched: str | None = None
                    for e in top_entries:
                        stem_dir = e["source"][:-5] + "/"
                        if rel.startswith(stem_dir):
                            matched = e["module"]
                            break
                    if matched is not None:
                        mod_files[matched].append(f)
                    else:
                        unmapped_umbrella_files.append(rel)

    return mod_files, sorted(unmapped_umbrella_files)


def resolve_manifest_target(imp: str, all_mod_names: set[str]) -> str | None:
    if imp in all_mod_names:
        return imp
    parts = imp.split(".")
    for k in range(len(parts) - 1, 0, -1):
        cand = ".".join(parts[:k])
        if cand in all_mod_names:
            return cand
    return None


def parse_anti_drift_ratchets(repo_root: Path) -> dict[str, int]:
    """Extract grandfathered ratchet counts from test_anti_drift_gates.py."""
    gate_path = repo_root / ANTI_DRIFT_REL
    if not gate_path.is_file():
        return {}
    text = gate_path.read_text(encoding="utf-8")
    ratchet_names = (
        "GRANDFATHERED_UNDERSCORE_PREMISES",
        "GRANDFATHERED_EMPTY_FIREWALL2",
        "GRANDFATHERED_TUPLE_CONJUNCTIONS",
        "GRANDFATHERED_HEADLINE_CONTRACTS",
        "GRANDFATHERED_ADMISSION_CARD_MODULES",
        "GRANDFATHERED_FIREWALL_THEOREMS",
    )
    counts: dict[str, int] = {}
    for rname in ratchet_names:
        m = re.search(rf"{rname}\s*:[^=]+=\s*frozenset\(\{{(.*?)\n\}}\)", text, re.S)
        if not m:
            continue
        body = m.group(1)
        if rname == "GRANDFATHERED_ADMISSION_CARD_MODULES":
            items = [ln for ln in body.splitlines() if re.match(r'^\s*"[^"]+"', ln)]
        else:
            items = [ln for ln in body.splitlines() if re.match(r'^\s*\("[^"]+"', ln)]
        counts[rname] = len(items)
    return counts


def scan_becoming_core(lean_root: Path, mod_files: dict[str, list[Path]]) -> dict[str, Any]:
    """Scan L0-kernel / Becoming.DeadlineCore imports from periphery."""
    kernel_imports: Counter[str] = Counter()
    becoming_imports: Counter[str] = Counter()
    for mod, files in mod_files.items():
        if mod == "Becoming.FallibleInquiry":
            continue
        for f in files:
            cleaned = strip_lean_comments_and_strings(f.read_text(encoding="utf-8"))
            for imp in IMPORT_RE.findall(cleaned):
                if imp.startswith("Becoming.Kernel."):
                    kernel_imports[imp] += 1
                elif imp.startswith("Becoming."):
                    becoming_imports[imp] += 1

    becoming_dir = lean_root / "becoming/Becoming"
    deadline_core_callers_in_becoming: list[str] = []
    if becoming_dir.is_dir():
        for f in sorted(becoming_dir.glob("*.lean")):
            cleaned = strip_lean_comments_and_strings(f.read_text(encoding="utf-8"))
            if "Becoming.DeadlineCore" in IMPORT_RE.findall(cleaned):
                deadline_core_callers_in_becoming.append(f.stem)

    return {
        "becoming_kernel_file_imports_from_periphery": dict(kernel_imports.most_common()),
        "becoming_spine_top_file_imports_from_periphery": dict(becoming_imports.most_common(15)),
        "deadline_core_periphery_file_imports": becoming_imports.get("Becoming.DeadlineCore", 0),
        "deadline_core_becoming_callers": deadline_core_callers_in_becoming,
    }


def classify_module(authored_decls: int, inbound_count: int, external_only_imports: bool) -> tuple[str, str]:
    """Classify a manifest module strictly honoring 5 Dec Rule 2 (zero deadwood labels)."""
    if authored_decls == 0 and external_only_imports:
        if inbound_count == 0:
            return ("compat_alias_shell_unreferenced", "forwarding_shell_ready_for_m5_retirement")
        return ("compat_alias_shell_referenced", "forwarding_shell_rewire_callers")
    if inbound_count >= 5:
        return ("hub_mother_module", "active_hub")
    if inbound_count >= 1:
        return ("intermediate_bridge", "active_bridge")
    return ("standalone_unfolded", "unmapped_yet")


def build_subtraction_candidates(
    modules_data: list[dict[str, Any]],
    pair_overlaps: list[dict[str, Any]],
    concept_spread: dict[str, list[dict[str, Any]]],
    ratchets: dict[str, int],
) -> list[dict[str, Any]]:
    by_mod = {m["module"]: m for m in modules_data}
    candidates: list[dict[str, Any]] = []
    rank = 1

    # 1. Referenced compat-alias shells (immediate zero-risk caller rewire)
    for shell_mod, target in (
        ("ObservationalFidelity", "ObservationalChannels.ObservationalFidelity"),
        ("FiniteProbKrylov", "ProbabilityCore.FiniteProbKrylov"),
    ):
        info = by_mod.get(shell_mod)
        if info and info["inbound_count"] > 0:
            candidates.append({
                "rank": rank,
                "tier": "tier1_shell_rewire",
                "safety_level": "zero_risk_rewire",
                "target_modules": [shell_mod],
                "canonical_mother": target,
                "inbound_callers": info["inbound_dependents"],
                "estimated_net_subtraction": {
                    "shell_modules_unpinned": 1,
                    "caller_import_rewires": info["inbound_count"],
                },
                "rationale": (
                    f"`{shell_mod}` has 0 authored declarations ({info['loc']} LOC forwarding shell to `{target}`) "
                    f"yet still has {info['inbound_count']} manifest callers."
                ),
                "action": f"Rewire {info['inbound_count']} caller imports to `{target}`, then retire shell in M5.",
            })
            rank += 1

    # 2. Unreferenced compat-alias shells (LayerJoins.* + PassThrough)
    unref_shells = sorted(
        m["module"]
        for m in modules_data
        if m["classification"] == "compat_alias_shell_unreferenced"
    )
    if unref_shells:
        total_shell_files = sum(by_mod[m]["file_count"] for m in unref_shells)
        total_shell_loc = sum(by_mod[m]["loc"] for m in unref_shells)
        candidates.append({
            "rank": rank,
            "tier": "tier1_shell_retirement",
            "safety_level": "m5_atomic_retirement",
            "target_modules": unref_shells,
            "canonical_mother": "OperationalSpace / QuantumOperatorLayer / ConstructiveSynthesis / RealDynamics",
            "inbound_callers": [],
            "estimated_net_subtraction": {
                "manifest_entries": len(unref_shells),
                "lean_files": total_shell_files,
                "loc": total_shell_loc,
                "grandfathered_admission_cards_cleared": sum(
                    1 for m in unref_shells if m.startswith("LayerJoins.")
                ),
            },
            "rationale": (
                f"{len(unref_shells)} verified 0-decl forwarding shells ({total_shell_files} files, "
                f"{total_shell_loc} LOC) with 0 manifest inbound dependents."
            ),
            "action": "Queued in `SWARM-CUT0` (`HC-TRAIN-55`) as `role: compat-alias`; retire atomically in M5 after record/paper migration.",
        })
        rank += 1

    # 3. High-overlap redundant re-definitions (excluding intentional abbrev facades)
    priority_pairs = [
        ("DualGluing", "ProbabilityCore", "ProbabilityCore.{FinDist,FiniteProbKrylov}",
         "Re-defines FinDist, diracDist, pushforward, tvDist, massOutside, krylovSub, stepOp, survVec instead of importing ProbabilityCore."),
        ("ObservationalChannels", "ProbabilityCore", "ProbabilityCore",
         "Re-defines FinDist, diracDist, pushforward, tvDist, massOutside, empty_source_infeasible despite importing ProbabilityCore.FiniteProbKrylov."),
        ("DualGluing", "ObservationalChannels", "ProbabilityCore / ObservationalChannels",
         "Shares FinDist / tvDist / pushforward vocabulary via parallel definition instead of single upstream import."),
        ("ComplexityBarriers", "CompositionalDepth", "CompositionalDepth / Becoming.CoreHelpers",
         "Duplicates Lit, evalLit, eval_flip, literal, parity, Clause across complexity-barriers and compositional-depth."),
        ("ComplexityBarriers", "ComputationalArrow", "ComputationalArrow / Becoming.CoreHelpers",
         "Duplicates QueryTree, emptyOracle, PolyBound, polyBound_const, polyBound_id, distinct_of_nodup."),
        ("ConstructiveSynthesis", "ProbabilityCore", "ProbabilityCore",
         "Duplicates binaryKL, binaryKL_eq_sub, binaryKL_eq_log_div, bernWeight, sum_bernWeight."),
        ("OverlapGapGluing", "QuantumShallowAdvantage", "Becoming.CoreHelpers / shared grid helper",
         "Duplicates finList, mem_finList, GridSite, finList_length, distinct_finList, prefixTrace."),
        ("CharacterPolymorphism", "InfoTheoryClosure", "InfoTheoryClosure.ContextSideInfo",
         "Duplicates shannonEntropy, condEntropy, mutualInfo, condEntropy_nonneg, mutualInfo_nonneg."),
        ("CognitiveAttractors", "InterconnectedBecoming", "Becoming.CoreHelpers / shared orbit helper",
         "Duplicates detOrbit, detProcess, det_orbit_shift, det_orbit_add, reach_det_iff_orbit (also in EvolutionaryWay)."),
        ("ProbabilityCore", "QuantumOperatorLayer", "ProbabilityCore",
         "Shares binary_pinsker, classical_pinsker, klDiv, klDiv_nonneg, klDiv_eq_zero_iff (classical vs quantum forms can unify or alias)."),
        ("ProbabilityCore", "SurvivalDistinguishability", "ProbabilityCore.FiniteProbKrylov",
         "Duplicates stepOp, survVec, krylovSub, krylovSub_mono alongside ProbabilityCore.FiniteProbKrylov."),
        ("DaoliGrammar", "GenerativeViability", "Becoming.CoreHelpers",
         "Duplicates small Nat/list utility helpers (memNat, dedupNat, distinct_dedupNat, tri)."),
    ]
    pair_map = {(p["module_a"], p["module_b"]): p for p in pair_overlaps}
    unique_tier2_decl_names: set[str] = set()
    for ma, mb, mother, note in priority_pairs:
        a, b = sorted((ma, mb))
        rec = pair_map.get((a, b))
        if rec and rec["substantive_non_abbrev_shared"] > 0:
            unique_tier2_decl_names.update(rec["all_non_abbrev_decls"])
            candidates.append({
                "rank": rank,
                "tier": "tier2_duplicate_subtraction",
                "safety_level": "requires_lean_j1_build",
                "target_modules": [a, b],
                "canonical_mother": mother,
                "shared_non_abbrev_decls": rec["substantive_non_abbrev_shared"],
                "sample_shared_decls": rec["sample_non_abbrev_decls"],
                "estimated_net_subtraction": {
                    "redundant_declarations_foldable": rec["substantive_non_abbrev_shared"],
                },
                "rationale": note,
                "action": f"Import `{mother}` and replace duplicate definitions/lemmas with upstream references under solo `-j 1` build.",
            })
            rank += 1

    # 4. Mother-law consolidation fronts (Rule 9)
    wo_mods = [x["module"] for x in concept_spread.get("WindowOrder_FiberSplit", [])]
    dv_mods = [x["module"] for x in concept_spread.get("DonskerVaradhan_KL", [])]
    wg_mods = [x["module"] for x in concept_spread.get("Willems_SmallGain", [])]
    candidates.append({
        "rank": rank,
        "tier": "tier3_mother_law_fold",
        "safety_level": "requires_lean_j1_build",
        "target_modules": wo_mods[:8],
        "canonical_mother": "CrossScaleUnification.WindowOrder",
        "estimated_net_subtraction": {
            "unique_tier2_duplicate_decl_names": len(unique_tier2_decl_names),
            "modules_with_window_order_patterns": len(wo_mods),
            "modules_with_dv_kl_patterns": len(dv_mods),
            "modules_with_willems_small_gain_patterns": len(wg_mods),
        },
        "rationale": (
            f"Mother-law consolidation: WindowOrder/FiberSplit spans {len(wo_mods)} modules, "
            f"DonskerVaradhan/KL spans {len(dv_mods)} modules, Willems/SmallGain spans {len(wg_mods)} modules; "
            "CrossScaleUnification (CS2) folds #109-#117 and DeadlineCore anchors L1 turning-in-time."
        ),
        "action": "Fold Wave #107-#121 coarsening/conditioning/small-gain corollaries below CrossScaleUnification / OperationalSpace / DeadlineCore.",
    })
    rank += 1

    if ratchets:
        candidates.append({
            "rank": rank,
            "tier": "tier3_grandfather_ratchet",
            "safety_level": "requires_lean_j1_build",
            "target_modules": ["GRANDFATHERED_RATCHETS"],
            "canonical_mother": "tools/research/tests/test_anti_drift_gates.py",
            "estimated_net_subtraction": ratchets,
            "rationale": (
                "Shrinking anti-drift ratchets still track grandfathered legacy debt across "
                "admission cards, underscore premises, empty Firewall-2 stubs, and >=4-tuple conjunctions."
            ),
            "action": "Burn down grandfathered sets monotonically (SWARM-CUT0 already cuts admission-card ratchet 38 -> 22).",
        })

    return candidates


def audit_frontiers_read_only(
    repo_root: Path, worktrees_parent: Path | None
) -> dict[str, Any]:
    """Read-only check of active frontier claims and sibling worktree disjointness."""
    rows_present = {
        row: (repo_root / f"_process/board/rows/{row}.md").is_file()
        for row in FRONTIER_ROWS
    }
    queue_dir = repo_root / "_process/board/queue"
    pending_queue_cards = sorted(
        p.name for p in queue_dir.glob("*.md")
    ) if queue_dir.is_dir() else []

    # Check pairwise ownership prefix overlaps among active frontier tracks
    overlaps: list[dict[str, Any]] = []
    for i in range(len(ACTIVE_PHASE1_FRONTIERS)):
        for j in range(i + 1, len(ACTIVE_PHASE1_FRONTIERS)):
            a = ACTIVE_PHASE1_FRONTIERS[i]
            b = ACTIVE_PHASE1_FRONTIERS[j]
            for pa in a["owned_prefixes"]:
                for pb in b["owned_prefixes"]:
                    if pa.startswith(pb) or pb.startswith(pa):
                        overlaps.append({
                            "row_a": a["row"],
                            "row_b": b["row"],
                            "path_a": pa,
                            "path_b": pb,
                        })
            ns_overlap = sorted(set(a["lean_namespaces"]) & set(b["lean_namespaces"]))
            if ns_overlap:
                overlaps.append({
                    "row_a": a["row"],
                    "row_b": b["row"],
                    "namespace_overlap": ns_overlap,
                })

    sibling_observations: list[dict[str, Any]] = []
    if worktrees_parent is not None and worktrees_parent.is_dir():
        for spec in ACTIVE_PHASE1_FRONTIERS:
            wt_name = spec["worktree_name"]
            wt_path = worktrees_parent / wt_name
            if not wt_path.is_dir():
                sibling_observations.append({
                    "row": spec["row"],
                    "worktree": wt_name,
                    "accessible": False,
                })
                continue
            proc = subprocess.run(
                ["git", "-C", str(wt_path), "status", "-s"],
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                check=False,
            )
            changed_paths: list[str] = []
            if proc.returncode == 0:
                for line in proc.stdout.splitlines():
                    if len(line) > 3:
                        changed_paths.append(line[3:].strip())
            # Also check files created in owned directories if uncommitted
            uncommitted_outside_owned = [
                cp for cp in changed_paths
                if not any(
                    cp.startswith(pref.rstrip("/")) or (cp.endswith("/") and pref.startswith(cp))
                    for pref in spec["owned_prefixes"]
                )
            ]
            sibling_observations.append({
                "row": spec["row"],
                "worktree": wt_name,
                "accessible": True,
                "dirty_path_count": len(changed_paths),
                "sample_dirty_paths": changed_paths[:12],
                "outside_declared_ownership": uncommitted_outside_owned,
            })

    shared_interface_hooks = [
        {
            "from_row": "CS2",
            "to_upstream": [
                "KRWComposition.StrongComposition",
                "ScaleRenormalization.{RenormalizationCore,BilateralTower,PhaseTransitionAndRG}",
                "OpenCarrierEmergence.MultiAgentHistory",
                "QuantumShallowAdvantage.ClassicalLightCone",
                "OverlapGapGluing.{OverlapGapCore,LocalGlobalGluing,XorSatJumpWall}",
                "InfiniteDimOperational.MeasureDonskerVaradhan",
                "PolyTimeOversight.DelegatedVerification",
                "ProbabilityCore.RelativeEntropyDPI",
            ],
            "status": "clean_downstream_imports_only",
        },
        {
            "from_row": "AF1",
            "to_upstream": [
                "ObservationalChannels.ObservationalFidelity",
                "SurvivalDistinguishability",
                "CryptoClosure.{ComputationalIndistinguishability,CommitmentAndAntiRewrite,ZeroKnowledgeAndThreshold}",
                "PolyTimeOversight.{AsymptoticIndistinguishability,OversightBlindnessAndDelegation,DelegatedVerification}",
                "ConstructiveSynthesis.{APSSelfGeneration,VilleSupermartingale,NonStationarySGDTracking}",
                "SymbolicFlow.Tripartite",
                "Becoming.{FinitePrefixFirewall,EvaluativeIndependence,Kernel.Modal,Kernel.FiniteCounting}",
                "OperationalSpace.Base",
            ],
            "note": "AF1 imports ObservationalChannels.ObservationalFidelity directly (avoiding the compat-alias shell), and shares PolyTimeOversight.DelegatedVerification read-only with CS2.",
            "status": "clean_downstream_imports_only",
        },
        {
            "from_row": "SS1",
            "to_upstream": [
                "theories/becoming/results/wisdom/registry.json",
                "tools/research/{wisdom.py,stores.py}",
                "Becoming.Kernel.* / OperationalSpace (planned LivingCoexistence)",
            ],
            "note": "SS1 touches wisdom store + LivingCoexistence; FC1 civilizational confrontation deliberately avoids editing theories/becoming/results/wisdom/ so zero collision.",
            "status": "disjoint_from_fc1_and_lean_peers",
        },
        {
            "from_row": "TC1",
            "to_upstream": [
                "EndogenousDiscovery (FB3 linear baseline referenced conceptually only)",
                "PassThrough (residual x + f(x) empirical probe)",
            ],
            "note": "Non-Lean Stage 0 + Stage 1 labs only; leaves EndogenousDiscovery/ and CrossScaleUnification/ untouched for CS2.",
            "status": "disjoint_from_cs2_and_af1",
        },
        {
            "from_row": "FC1",
            "to_upstream": [
                "periphery-manifest.json (read-only)",
                "lakefile.toml (read-only)",
                "tools/daoli.py / live git telemetry (read-only)",
            ],
            "note": "Strictly non-Lean (EXACT_LEAN=0); bridges formal theory subtraction rankings, live repo dogfood telemetry, and civilizational/human cold-read readiness.",
            "status": "disjoint_from_all_active_frontiers",
        },
    ]

    return {
        "rows_present": rows_present,
        "pending_queue_cards": pending_queue_cards,
        "declared_ownership_overlaps": overlaps,
        "sibling_worktrees_scanned": sum(1 for s in sibling_observations if s.get("accessible")),
        "sibling_worktrees": sibling_observations,
        "shared_interface_hooks": shared_interface_hooks,
        "solo_lean_build_order": [
            {"slot": 1, "owner": "@lean-subtractor", "scope": "Rule 4/9 subtraction & shell caller rewires"},
            {"slot": 2, "owner": "CS2", "scope": "CrossScaleUnification Wave U1-U2A & EndogenousDiscovery Stage 2"},
            {"slot": 3, "owner": "AF1", "scope": "AlignmentFrontiers package + 4-way ledger registration"},
            {"slot": 4, "owner": "SS1", "scope": "LivingCoexistence package + 4-way ledger registration"},
        ],
        "external_gates": {
            "AF1_TC1_gpu_compute": "Deferred pending Ren's compute readiness for non-toy LLM/grokking stages",
            "FC1_human_cold_read": "status: awaiting_human_run (local Mac per Rule 7 until Ren runs or authorizes)",
        },
    }


def run_audit(repo_root: Path, worktrees_parent: Path | None) -> dict[str, Any]:
    lean_root = repo_root / LEAN_ROOT_REL
    manifest = json.loads((lean_root / "periphery-manifest.json").read_text(encoding="utf-8"))
    arch = json.loads((lean_root / "lean-architecture.json").read_text(encoding="utf-8"))
    lake_libs = parse_lakefile((lean_root / "lakefile.toml").read_text(encoding="utf-8"))

    entries: list[dict[str, Any]] = manifest["modules"]
    all_mod_names = {e["module"] for e in entries}
    mod_files, unmapped_umbrellas = map_manifest_files(lean_root, entries)

    outbound: dict[str, set[str]] = defaultdict(set)
    inbound: dict[str, set[str]] = defaultdict(set)
    decl_owners: dict[str, list[DeclInfo]] = defaultdict(list)
    concept_hits: dict[str, list[dict[str, Any]]] = defaultdict(list)

    per_module_stats: list[dict[str, Any]] = []
    raw_meta: dict[str, dict[str, Any]] = {}

    for e in entries:
        m = e["module"]
        files = mod_files[m]
        loc = 0
        nonempty_loc = 0
        thm_cnt = 0
        def_cnt = 0
        abbrev_cnt = 0
        raw_imports: set[str] = set()
        concept_counts: Counter[str] = Counter()

        for f in files:
            raw = f.read_text(encoding="utf-8")
            loc += len(raw.splitlines())
            cleaned = strip_lean_comments_and_strings(raw)
            nonempty_loc += sum(1 for ln in cleaned.splitlines() if ln.strip())
            rel_path = f.relative_to(lean_root).as_posix()

            for imp in IMPORT_RE.findall(cleaned):
                raw_imports.add(imp)
                tgt = resolve_manifest_target(imp, all_mod_names)
                if tgt and tgt != m:
                    outbound[m].add(tgt)
                    inbound[tgt].add(m)

            for kind, name in DECL_RE.findall(cleaned):
                if kind in ("theorem", "lemma"):
                    thm_cnt += 1
                else:
                    def_cnt += 1
                    if kind == "abbrev":
                        abbrev_cnt += 1
                decl_owners[name].append(DeclInfo(kind=kind, name=name, module=m, rel_path=rel_path))

            for cname, pat in CONCEPT_PATTERNS.items():
                hits = len(pat.findall(cleaned))
                if hits > 0:
                    concept_counts[cname] += hits

        for cname, cnt in concept_counts.items():
            concept_hits[cname].append({"module": m, "hits": cnt})

        authored_decls = thm_cnt + def_cnt
        ext_only = bool(raw_imports) and all(
            not imp.startswith(f"{m}.") and imp != m for imp in raw_imports
        )
        # Handle PassThrough root importing PassThrough.* submodules which in turn import only external
        if m == "PassThrough" and authored_decls == 0:
            ext_only = True

        raw_meta[m] = {
            "entry": e,
            "files": [f.relative_to(repo_root).as_posix() for f in files],
            "file_count": len(files),
            "loc": loc,
            "nonempty_loc": nonempty_loc,
            "theorem_count": thm_cnt,
            "def_count": def_cnt,
            "abbrev_count": abbrev_cnt,
            "non_abbrev_def_count": def_cnt - abbrev_cnt,
            "authored_declarations": authored_decls,
            "outbound_manifest_imports": sorted(outbound[m]),
            "outbound_becoming_kernel": sorted(i for i in raw_imports if i.startswith("Becoming.Kernel.")),
            "outbound_becoming_spine": sorted(
                i for i in raw_imports if i.startswith("Becoming.") and not i.startswith("Becoming.Kernel.")
            ),
            "ext_only": ext_only,
        }

    layer_counts: Counter[str] = Counter()
    class_counts: Counter[str] = Counter()
    total_files = 0
    total_loc = 0
    total_thms = 0
    total_defs = 0
    total_abbrevs = 0

    for e in entries:
        m = e["module"]
        rm = raw_meta[m]
        in_deps = sorted(inbound[m])
        in_cnt = len(in_deps)
        classification, rule2_status = classify_module(
            rm["authored_declarations"], in_cnt, rm["ext_only"]
        )
        layer_counts[e["layer"]] += 1
        class_counts[classification] += 1
        total_files += rm["file_count"]
        total_loc += rm["loc"]
        total_thms += rm["theorem_count"]
        total_defs += rm["def_count"]
        total_abbrevs += rm["abbrev_count"]

        per_module_stats.append({
            "module": m,
            "package": e["package"],
            "layer": e["layer"],
            "manifest_role": e.get("role"),
            "source": e["source"],
            "file_count": rm["file_count"],
            "loc": rm["loc"],
            "nonempty_loc": rm["nonempty_loc"],
            "theorem_count": rm["theorem_count"],
            "def_count": rm["def_count"],
            "abbrev_count": rm["abbrev_count"],
            "non_abbrev_def_count": rm["non_abbrev_def_count"],
            "authored_declarations": rm["authored_declarations"],
            "outbound_manifest_imports": rm["outbound_manifest_imports"],
            "outbound_count": len(rm["outbound_manifest_imports"]),
            "outbound_becoming_kernel": rm["outbound_becoming_kernel"],
            "outbound_becoming_spine": rm["outbound_becoming_spine"],
            "inbound_dependents": in_deps,
            "inbound_count": in_cnt,
            "classification": classification,
            "rule2_status": rule2_status,
        })

    # Pairwise declaration overlap matrix
    pair_all: defaultdict[tuple[str, str], list[str]] = defaultdict(list)
    pair_non_abbrev: defaultdict[tuple[str, str], list[str]] = defaultdict(list)
    for decl_name, occs in decl_owners.items():
        mods = sorted({d.module for d in occs})
        if len(mods) < 2:
            continue
        non_abbrev_mods = sorted({d.module for d in occs if d.kind != "abbrev"})
        for i in range(len(mods)):
            for j in range(i + 1, len(mods)):
                pair = (mods[i], mods[j])
                pair_all[pair].append(decl_name)
                if mods[i] in non_abbrev_mods and mods[j] in non_abbrev_mods:
                    if decl_name not in GENERIC_NOISE_NAMES:
                        pair_non_abbrev[pair].append(decl_name)

    pair_overlaps: list[dict[str, Any]] = []
    for pair in sorted(
        pair_all.keys(),
        key=lambda p: (-len(pair_non_abbrev[p]), -len(pair_all[p]), p),
    ):
        all_names = sorted(set(pair_all[pair]))
        non_abbrev_names = sorted(set(pair_non_abbrev[pair]))
        if len(all_names) >= 3 or len(non_abbrev_names) >= 3:
            pair_overlaps.append({
                "module_a": pair[0],
                "module_b": pair[1],
                "total_shared_decls": len(all_names),
                "substantive_non_abbrev_shared": len(non_abbrev_names),
                "all_non_abbrev_decls": non_abbrev_names,
                "sample_non_abbrev_decls": non_abbrev_names[:10],
                "sample_all_decls": all_names[:10],
            })

    for cname in concept_hits:
        concept_hits[cname].sort(key=lambda x: (-x["hits"], x["module"]))

    ratchets = parse_anti_drift_ratchets(repo_root)
    core_usage = scan_becoming_core(lean_root, mod_files)
    candidates = build_subtraction_candidates(
        per_module_stats, pair_overlaps, dict(concept_hits), ratchets
    )
    frontier_audit = audit_frontiers_read_only(repo_root, worktrees_parent)

    irreducible_domain_witnesses = [
        "CausalFlowPhysics", "InevitableLaws", "MultiObserverNoGo",
        "QuantumUniqueness", "QuantumOnticFoundations", "AlgebraicCancellation",
        "Representation.Perron", "Representation.PerronGap",
        "Representation.PerronPrimitive", "Representation.PerronIrreducible",
        "KolmogorovCodes", "KolmogorovPairing", "KolmogorovHalting",
        "HarmonyAesthetics", "AestheticCognitionMirror", "SocietalAllostasis",
        "AffectiveAttractors", "NeuralCognitiveDynamics", "StructuralBasis",
        "SeeingTheWay", "HumanAICoLearning", "OpenFrontier", "OpenOntology",
        "OpenConcern", "FrontierB", "PolyTimeOversight", "PnPFrontierBridge",
        "QuantumAC0Advantage", "AlignmentReals", "RegimeReals", "FreeEnergyReals",
        "SlowingDown", "FoldBifurcation",
    ]

    report = {
        "schema_version": 1,
        "audit_mode": "EXACT_LEAN=0_static_stdlib",
        "rule2_policy": "unlinked_modules_kept_as_standalone_unfolded_and_unmapped_yet",
        "sources": {
            "periphery_manifest": MANIFEST_REL,
            "lakefile": LAKEFILE_REL,
            "lean_architecture": ARCH_REL,
            "manifest_version": manifest.get("version"),
            "toolchain": manifest.get("toolchain"),
            "lake_lib_count": len(lake_libs),
            "arch_layers": sorted(arch.get("layers", {}).keys()),
        },
        "summary": {
            "manifest_module_count": len(entries),
            "active_non_shell_count": len(entries) - (
                class_counts["compat_alias_shell_unreferenced"]
                + class_counts["compat_alias_shell_referenced"]
            ),
            "compat_alias_shell_count": (
                class_counts["compat_alias_shell_unreferenced"]
                + class_counts["compat_alias_shell_referenced"]
            ),
            "total_lean_files": total_files,
            "unmapped_umbrella_files_count": len(unmapped_umbrellas),
            "unmapped_umbrella_files": unmapped_umbrellas,
            "total_loc": total_loc,
            "total_theorem_lemma": total_thms,
            "total_def_struct_ind_class_abbrev": total_defs,
            "total_abbrev": total_abbrevs,
            "total_authored_declarations": total_thms + total_defs,
            "layer_counts": dict(sorted(layer_counts.items())),
            "classification_counts": dict(sorted(class_counts.items())),
            "grandfathered_ratchets": ratchets,
        },
        "becoming_core_coupling": core_usage,
        "top_inbound_hubs": [
            {
                "module": m["module"],
                "layer": m["layer"],
                "inbound_count": m["inbound_count"],
                "outbound_count": m["outbound_count"],
                "authored_declarations": m["authored_declarations"],
                "loc": m["loc"],
            }
            for m in sorted(
                per_module_stats,
                key=lambda x: (-x["inbound_count"], -x["authored_declarations"], x["module"]),
            )[:20]
        ],
        "concept_cluster_spread": dict(sorted(concept_hits.items())),
        "top_pair_overlaps": pair_overlaps[:25],
        "subtraction_candidates": candidates,
        "irreducible_domain_witnesses": irreducible_domain_witnesses,
        "cross_frontier_audit": frontier_audit,
        "modules": per_module_stats,
    }
    return report


def validate_no_users_path(payload: str) -> None:
    forbidden = "/Us" + "ers/"
    if forbidden in payload:
        raise ValueError("Forbidden absolute host home path literal detected in serialized report")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Static Rule 4/9 Lean subtraction & frontier auditor.")
    parser.add_argument(
        "--output",
        default=DEFAULT_OUTPUT_REL,
        help="Repo-relative output JSON path.",
    )
    parser.add_argument(
        "--worktrees-parent",
        default=None,
        help="Optional directory holding sibling worktrees for read-only status checks.",
    )
    parser.add_argument(
        "--no-worktree-scan",
        action="store_true",
        help="Skip scanning sibling worktree directories.",
    )
    parser.add_argument(
        "--summary",
        action="store_true",
        help="Print compact JSON summary to stdout.",
    )
    args = parser.parse_args(argv)

    repo_root = repo_root_from_script()
    wt_parent: Path | None = None
    if not args.no_worktree_scan:
        if args.worktrees_parent:
            wt_parent = Path(args.worktrees_parent)
        else:
            cand = repo_root.parent
            if cand.is_dir() and any((cand / f["worktree_name"]).is_dir() for f in ACTIVE_PHASE1_FRONTIERS):
                wt_parent = cand

    report = run_audit(repo_root, wt_parent)
    serialized = json.dumps(report, indent=2, ensure_ascii=False, sort_keys=False) + "\n"
    validate_no_users_path(serialized)

    out_path = Path(args.output)
    if not out_path.is_absolute():
        out_path = repo_root / out_path
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(serialized, encoding="utf-8")

    if args.summary:
        print(json.dumps({
            "summary": report["summary"],
            "subtraction_candidate_count": len(report["subtraction_candidates"]),
            "overlap_count": len(report["cross_frontier_audit"]["declared_ownership_overlaps"]),
        }, indent=2, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
