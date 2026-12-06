#!/usr/bin/env python3
"""Static verifier for UFOLD2 Wave A1 (`ufold2-prob`): probability-hub duplicate folding.

Pure Python 3 stdlib only (`EXACT_LEAN=0`; never invokes `lean` or `lake`).
Zero bare `assert` statements (`-O`-safe); all checks use explicit `ValueError`.
All emitted paths are strictly repo-relative (zero absolute host home path literals).
"""
from __future__ import annotations

import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
import sys
from typing import Any

sys.dont_write_bytecode = True

LEAN_ROOT_REL = "experiments/integrated-correction/general-framework/generative-basis/lean"
ARCH_REL = f"{LEAN_ROOT_REL}/lean-architecture.json"
MANIFEST_REL = f"{LEAN_ROOT_REL}/periphery-manifest.json"
LAKEFILE_REL = f"{LEAN_ROOT_REL}/lakefile.toml"
UFOLD1_ROW_REL = "_process/board/rows/UFOLD1.md"
DEFAULT_REPORT_REL = "experiments/ufold2-subtraction-kit/prob/results/prob_fold_report.json"

IMPORT_RE = re.compile(r"(?m)^\s*import\s+([^\s]+)")
MODIFIERS_PREFIX = (
    r"(?:@\[[^\]]*\]|public|private|protected|noncomputable|partial|unsafe|scoped(?:\[[^\]]*\])?|local)"
)
DECL_RE = re.compile(
    rf"(?m)^\s*(?:{MODIFIERS_PREFIX}\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|class)\s+([^\s:(\[{⦃]+)"
)
SORRY_RE = re.compile(r"\b(?:sorry|admit)\b")
AXIOM_RE = re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\s+")

RANK5_FOLDED: tuple[dict[str, str], ...] = (
    {
        "name": "FinDist.ext",
        "qualified": "ObservationalFidelity.FinDist.ext",
        "file": f"{LEAN_ROOT_REL}/observational-channels/ObservationalChannels/ObservationalFidelity.lean",
        "upstream": "FiniteProb.FinDist.ext",
        "rank": "rank_5",
    },
    {
        "name": "pushforward_comp",
        "qualified": "ObservationalFidelity.pushforward_comp",
        "file": f"{LEAN_ROOT_REL}/observational-channels/ObservationalChannels/ObservationalFidelity.lean",
        "upstream": "FiniteProb.pushforward_comp",
        "rank": "rank_5",
    },
    {
        "name": "tvDist_nonneg",
        "qualified": "ObservationalFidelity.tvDist_nonneg",
        "file": f"{LEAN_ROOT_REL}/observational-channels/ObservationalChannels/ObservationalFidelity.lean",
        "upstream": "FiniteProb.tvDist_nonneg",
        "rank": "rank_5",
    },
    {
        "name": "tvDist_self",
        "qualified": "ObservationalFidelity.tvDist_self",
        "file": f"{LEAN_ROOT_REL}/observational-channels/ObservationalChannels/ObservationalFidelity.lean",
        "upstream": "FiniteProb.tvDist_self",
        "rank": "rank_5",
    },
    {
        "name": "tvDist_symm",
        "qualified": "ObservationalFidelity.tvDist_symm",
        "file": f"{LEAN_ROOT_REL}/observational-channels/ObservationalChannels/ObservationalFidelity.lean",
        "upstream": "FiniteProb.tvDist_symm",
        "rank": "rank_5",
    },
    {
        "name": "tvDist_triangle",
        "qualified": "ObservationalFidelity.tvDist_triangle",
        "file": f"{LEAN_ROOT_REL}/observational-channels/ObservationalChannels/ObservationalFidelity.lean",
        "upstream": "FiniteProb.tvDist_triangle",
        "rank": "rank_5",
    },
    {
        "name": "tvDist_pushforward_le",
        "qualified": "ObservationalFidelity.tvDist_pushforward_le",
        "file": f"{LEAN_ROOT_REL}/observational-channels/ObservationalChannels/ObservationalFidelity.lean",
        "upstream": "FiniteProb.tvDist_pushforward_le",
        "rank": "rank_5",
    },
    {
        "name": "massOutside_nonneg",
        "qualified": "ObservationalFidelity.massOutside_nonneg",
        "file": f"{LEAN_ROOT_REL}/observational-channels/ObservationalChannels/ObservationalFidelity.lean",
        "upstream": "FiniteProb.massOutside_nonneg",
        "rank": "rank_5",
    },
    {
        "name": "optimal_query_tv_floor",
        "qualified": "ObservationalFidelity.optimal_query_tv_floor",
        "file": f"{LEAN_ROOT_REL}/observational-channels/ObservationalChannels/ObservationalFidelity.lean",
        "upstream": "FiniteProb.optimal_query_tv_floor",
        "rank": "rank_5",
    },
    {
        "name": "empty_source_infeasible",
        "qualified": "ObservationalFidelity.empty_source_infeasible",
        "file": f"{LEAN_ROOT_REL}/observational-channels/ObservationalChannels/ObservationalFidelity.lean",
        "upstream": "FiniteProb.empty_source_infeasible",
        "rank": "rank_5",
    },
)

RANK9_FOLDED: tuple[dict[str, str], ...] = (
    {
        "name": "bernWeight",
        "qualified": "ConstructiveSynthesis.WaldChernoff.bernWeight",
        "file": f"{LEAN_ROOT_REL}/constructive-synthesis/ConstructiveSynthesis/WaldChernoffDetectionTheory.lean",
        "upstream": "ProbabilityCore.bernWeight",
        "rank": "rank_9",
    },
    {
        "name": "bernWeight_nonneg",
        "qualified": "ConstructiveSynthesis.WaldChernoff.bernWeight_nonneg",
        "file": f"{LEAN_ROOT_REL}/constructive-synthesis/ConstructiveSynthesis/WaldChernoffDetectionTheory.lean",
        "upstream": "ProbabilityCore.bernWeight_nonneg",
        "rank": "rank_9",
    },
    {
        "name": "sum_bernWeight",
        "qualified": "ConstructiveSynthesis.WaldChernoff.sum_bernWeight",
        "file": f"{LEAN_ROOT_REL}/constructive-synthesis/ConstructiveSynthesis/WaldChernoffDetectionTheory.lean",
        "upstream": "ProbabilityCore.sum_bernWeight",
        "rank": "rank_9",
    },
    {
        "name": "binaryKL",
        "qualified": "ConstructiveSynthesis.WaldChernoff.binaryKL",
        "file": f"{LEAN_ROOT_REL}/constructive-synthesis/ConstructiveSynthesis/WaldChernoffDetectionTheory.lean",
        "upstream": "ProbabilityCore.binaryKL",
        "rank": "rank_9",
    },
    {
        "name": "binaryKL_eq_sub",
        "qualified": "ConstructiveSynthesis.WaldChernoff.binaryKL_eq_sub",
        "file": f"{LEAN_ROOT_REL}/constructive-synthesis/ConstructiveSynthesis/WaldChernoffDetectionTheory.lean",
        "upstream": "ProbabilityCore.binaryKL_eq_sub",
        "rank": "rank_9",
    },
    {
        "name": "binaryKL_eq_log_div",
        "qualified": "ConstructiveSynthesis.WaldChernoff.binaryKL_eq_log_div",
        "file": f"{LEAN_ROOT_REL}/constructive-synthesis/ConstructiveSynthesis/WaldChernoffDetectionTheory.lean",
        "upstream": "ProbabilityCore.binaryKL_eq_log_div",
        "rank": "rank_9",
    },
    {
        "name": "binaryKL_nonneg",
        "qualified": "ConstructiveSynthesis.WaldChernoff.binaryKL_nonneg",
        "file": f"{LEAN_ROOT_REL}/constructive-synthesis/ConstructiveSynthesis/WaldChernoffDetectionTheory.lean",
        "upstream": "ProbabilityCore.binaryKL_nonneg",
        "rank": "rank_9",
    },
)

BONUS_FOLDED: tuple[dict[str, str], ...] = (
    {
        "name": "realOrderedScale_rightCancellative",
        "qualified": "ConstructiveSynthesis.StochasticDissipativity.realOrderedScale_rightCancellative",
        "file": f"{LEAN_ROOT_REL}/constructive-synthesis/ConstructiveSynthesis/StochasticDissipativity.lean",
        "upstream": "_root_.OperationalSpace.realOrderedScale_rightCancellative",
        "rank": "bonus_cs_os",
    },
)

PRESERVED_OBSERVATIONAL_FIDELITY_EXPORTS: tuple[str, ...] = (
    "ObservationalFidelity.FinDist",
    "ObservationalFidelity.FinDist.ext",
    "ObservationalFidelity.diracDist",
    "ObservationalFidelity.pushforward",
    "ObservationalFidelity.pushforward_comp",
    "ObservationalFidelity.tvDist",
    "ObservationalFidelity.tvDist_nonneg",
    "ObservationalFidelity.tvDist_self",
    "ObservationalFidelity.tvDist_symm",
    "ObservationalFidelity.tvDist_triangle",
    "ObservationalFidelity.tvDist_pushforward_le",
    "ObservationalFidelity.massOutside",
    "ObservationalFidelity.massOutside_nonneg",
    "ObservationalFidelity.optimal_query_tv_floor",
    "ObservationalFidelity.empty_source_infeasible",
    "ObservationalFidelity.diagSupport",
    "ObservationalFidelity.diagSupport_fst_eq_snd",
    "ObservationalFidelity.diagLift",
    "ObservationalFidelity.fourFifthsBool",
    "ObservationalFidelity.oneFifthBool",
    "ObservationalFidelity.uniformPairBool",
    "ObservationalFidelity.fairBool",
)

ZERO_AXIOM_CS_FILES: tuple[str, ...] = (
    "ConstructiveSynthesis/ReflectiveCaptureAndOpenFuture.lean",
    "ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureTheory.lean",
    "ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureClocks.lean",
    "ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureOpenFuture.lean",
    "ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureWitnesses.lean",
)

ZERO_AXIOM_FORBIDDEN_IMPORT_PREFIXES: tuple[str, ...] = (
    "Mathlib",
    "OperationalSpace",
    "ProbabilityCore",
    "ObservationalChannels",
    "RealDynamics",
    "FreeEnergyReals",
    "QuantumOperatorLayer",
    "UniversalKernel",
    "GenerativeViability",
    "ScaleIrreducibility",
)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def repo_root_from_script() -> Path:
    root = Path(__file__).resolve().parents[3]
    require((root / ARCH_REL).is_file(), f"Missing {ARCH_REL} relative to repo root")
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


def check_no_host_home_literal(payload: str, label: str) -> None:
    forbidden = "/" + "Users/"
    if forbidden in payload:
        raise ValueError(f"Forbidden host home path literal detected in {label}")


def scan_pkg_decls(pkg_dir: Path) -> tuple[dict[str, set[str]], dict[str, set[str]], dict[str, list[str]]]:
    """Return (all_decls_by_name -> kinds, non_abbrev_by_name -> kinds, file_imports)."""
    all_decls: dict[str, set[str]] = defaultdict(set)
    non_abbrev: dict[str, set[str]] = defaultdict(set)
    file_imports: dict[str, list[str]] = {}
    for lf in sorted(pkg_dir.rglob("*.lean")):
        raw = lf.read_text(encoding="utf-8")
        cleaned = strip_lean_comments_and_strings(raw)
        rel = lf.relative_to(pkg_dir).as_posix()
        file_imports[rel] = IMPORT_RE.findall(cleaned)
        for kind, name in DECL_RE.findall(cleaned):
            all_decls[name].add(kind)
            if kind != "abbrev":
                non_abbrev[name].add(kind)
    return dict(all_decls), dict(non_abbrev), file_imports


def detect_cycles(graph: dict[str, set[str]]) -> list[list[str]]:
    """Return any cycles in a directed graph (empty list iff acyclic)."""
    state: dict[str, int] = {}  # 0=unvisited, 1=visiting, 2=done
    stack: list[str] = []
    cycles: list[list[str]] = []

    def dfs(node: str) -> None:
        state[node] = 1
        stack.append(node)
        for nxt in sorted(graph.get(node, set())):
            st = state.get(nxt, 0)
            if st == 1:
                idx = stack.index(nxt)
                cycles.append(stack[idx:] + [nxt])
            elif st == 0:
                dfs(nxt)
        stack.pop()
        state[node] = 2

    for n in sorted(graph):
        if state.get(n, 0) == 0:
            dfs(n)
    return cycles


def verify_dual_gluing_ownership(repo_root: Path) -> dict[str, Any]:
    """Verify DualGluing lives under consequence-duality/ (UFOLD1-owned) and has no lean/dual-gluing/ dir."""
    lean_root = repo_root / LEAN_ROOT_REL
    dual_gluing_dir = lean_root / "dual-gluing"
    require(not dual_gluing_dir.exists(), "Unexpected lean/dual-gluing/ directory exists")

    lake_text = (repo_root / LAKEFILE_REL).read_text(encoding="utf-8")
    dual_block = None
    for block in lake_text.split("[[lean_lib]]")[1:]:
        if 'name = "DualGluing"' in block:
            dual_block = block
            break
    require(dual_block is not None, "DualGluing [[lean_lib]] block missing from lakefile.toml")
    m_src = re.search(r'(?m)^srcDir\s*=\s*"([^"]+)"', dual_block or "")
    require(m_src is not None and m_src.group(1) == "consequence-duality", "DualGluing srcDir mismatch")

    ufold1_path = repo_root / UFOLD1_ROW_REL
    if not ufold1_path.exists():
        ufold1_path = repo_root / "_process/board/closed/UFOLD1.md"
    ufold1_text = ufold1_path.read_text(encoding="utf-8")
    require("consequence-duality" in ufold1_text, "UFOLD1 row does not list consequence-duality/")

    return {
        "module": "DualGluing",
        "lakefile_src_dir": "consequence-duality",
        "dual_gluing_dir_exists": False,
        "owned_by": "UFOLD1 (order: 214, Slot 7)",
        "ranks_covered_by_ufold1": ["rank_4", "rank_6"],
        "ufold2_prob_action": "skipped_strictly_untouched_disjoint_ownership",
    }


def verify_module_checker_scans(repo_root: Path) -> dict[str, Any]:
    """Run module_checker strict/legacy static scanners (EXACT_LEAN=0) on both owned packages."""
    lean_root = repo_root / LEAN_ROOT_REL
    if str(lean_root) not in sys.path:
        sys.path.insert(0, str(lean_root))
    import module_checker as mc  # type: ignore[import-not-found]

    pkg_results: dict[str, Any] = {}
    barrel_rel_paths = frozenset({
        f"{LEAN_ROOT_REL}/observational-channels/ObservationalChannels.lean",
        f"{LEAN_ROOT_REL}/constructive-synthesis/ConstructiveSynthesis.lean",
        f"{LEAN_ROOT_REL}/constructive-synthesis/ConstructiveSynthesis/PartialObsSynthesis.lean",
        f"{LEAN_ROOT_REL}/constructive-synthesis/ConstructiveSynthesis/APSSelfGeneration.lean",
        f"{LEAN_ROOT_REL}/constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFuture.lean",
        f"{LEAN_ROOT_REL}/constructive-synthesis/ConstructiveSynthesis/WaldChernoffDetection.lean",
        f"{LEAN_ROOT_REL}/constructive-synthesis/ConstructiveSynthesis/NonStationarySGDTracking.lean",
    })
    for pkg_slug, target in (
        ("observational-channels", "ObservationalChannels"),
        ("constructive-synthesis", "ConstructiveSynthesis"),
    ):
        pkg_dir = lean_root / pkg_slug
        scanned_files = 0
        barrel_files = 0
        total_public_decls = 0
        total_private_decls = 0
        public_decl_map: dict[str, str] = {}

        for lf in sorted(pkg_dir.rglob("*.lean")):
            src = lf.read_text(encoding="utf-8")
            cleaned = strip_lean_comments_and_strings(src)
            rel = lf.relative_to(repo_root).as_posix()
            require(not SORRY_RE.search(cleaned), f"sorry/admit found in {rel}")
            require(not AXIOM_RE.search(cleaned), f"custom axiom found in {rel}")

            is_barrel = rel in barrel_rel_paths
            pub_decls, priv_decls = mc.strict_scan_split(src, target=target, allow_empty=is_barrel)
            if is_barrel:
                require(len(pub_decls) == 0 and len(priv_decls) == 0, f"Expected empty barrel file: {rel}")
                barrel_files += 1
            leg = mc.normalized_legacy_scan(src)
            require(
                leg["declarations"] == pub_decls,
                f"module_checker strict vs legacy declaration scan mismatch in {rel}",
            )
            scanned_files += 1
            total_public_decls += len(pub_decls)
            total_private_decls += len(priv_decls)
            for item in pub_decls:
                public_decl_map[item["name"]] = item["kind"]

        pkg_results[target] = {
            "scanned_lean_files": scanned_files,
            "barrel_files": barrel_files,
            "public_declarations": total_public_decls,
            "private_declarations": total_private_decls,
            "strict_legacy_scan_match": True,
            "sorry_or_axiom_count": 0,
            "public_decl_map": public_decl_map,
        }
    return pkg_results


def verify_ufold2_prob(repo_root: Path) -> dict[str, Any]:
    """Run all static EXACT_LEAN=0 checks and return the structured fold report."""
    lean_root = repo_root / LEAN_ROOT_REL
    arch = json.loads((repo_root / ARCH_REL).read_text(encoding="utf-8"))
    layers = arch.get("layers", {})

    # 1. Verify DAG layer membership
    require("ProbabilityCore" in layers["L2-continuous"]["modules"], "ProbabilityCore not in L2-continuous")
    require("ObservationalChannels" in layers["L2-continuous"]["modules"], "ObservationalChannels not in L2-continuous")
    require("ConstructiveSynthesis" in layers["L1-L3-constructive"]["modules"], "ConstructiveSynthesis not in L1-L3-constructive")
    require("OperationalSpace" in layers["L0-universal"]["modules"], "OperationalSpace not in L0-universal")

    # 2. Scan declarations and imports across upstream & owned packages
    _, os_non_abbrev, os_imps = scan_pkg_decls(lean_root / "operational-space")
    _, pc_non_abbrev, pc_imps = scan_pkg_decls(lean_root / "probability-core")
    _, oc_non_abbrev, oc_imps = scan_pkg_decls(lean_root / "observational-channels")
    _, cs_non_abbrev, cs_imps = scan_pkg_decls(lean_root / "constructive-synthesis")

    # 3. Verify package-level DAG & zero cycles among the 4 probability-hub packages
    pkg_prefixes = {
        "OperationalSpace": "OperationalSpace",
        "ProbabilityCore": "ProbabilityCore",
        "ObservationalChannels": "ObservationalChannels",
        "ConstructiveSynthesis": "ConstructiveSynthesis",
    }
    pkg_graph: dict[str, set[str]] = {k: set() for k in pkg_prefixes}
    for pkg_name, imp_map in (
        ("OperationalSpace", os_imps),
        ("ProbabilityCore", pc_imps),
        ("ObservationalChannels", oc_imps),
        ("ConstructiveSynthesis", cs_imps),
    ):
        for imps in imp_map.values():
            for imp in imps:
                top = imp.split(".", 1)[0]
                if top in pkg_prefixes and top != pkg_name:
                    pkg_graph[pkg_name].add(top)

    pkg_cycles = detect_cycles(pkg_graph)
    require(not pkg_cycles, f"Package-level import cycle detected: {pkg_cycles}")
    require("ObservationalChannels" not in pkg_graph["ProbabilityCore"], "ProbabilityCore must not import ObservationalChannels")
    require("ConstructiveSynthesis" not in pkg_graph["ProbabilityCore"], "ProbabilityCore must not import ConstructiveSynthesis")
    require("ConstructiveSynthesis" not in pkg_graph["ObservationalChannels"], "ObservationalChannels must not import ConstructiveSynthesis")
    require("ProbabilityCore" in pkg_graph["ObservationalChannels"], "ObservationalChannels must import ProbabilityCore")
    require("ProbabilityCore" in pkg_graph["ConstructiveSynthesis"], "ConstructiveSynthesis must import ProbabilityCore")
    require("ObservationalChannels" in pkg_graph["ConstructiveSynthesis"], "ConstructiveSynthesis must import ObservationalChannels")

    # Also check explicit import in WaldChernoffDetectionTheory.lean
    wald_theory_imps = cs_imps.get("ConstructiveSynthesis/WaldChernoffDetectionTheory.lean", [])
    require(
        "ProbabilityCore.FiniteProbKrylov" in wald_theory_imps,
        "WaldChernoffDetectionTheory.lean must explicitly import ProbabilityCore.FiniteProbKrylov",
    )

    # 4. Verify 0-axiom isolation on ReflectiveCaptureAndOpenFuture*
    for rel_z in ZERO_AXIOM_CS_FILES:
        imps = cs_imps.get(rel_z, [])
        for imp in imps:
            for forb in ZERO_AXIOM_FORBIDDEN_IMPORT_PREFIXES:
                require(
                    imp != forb and not imp.startswith(forb + "."),
                    f"Zero-axiom isolation breach in {rel_z}: forbidden import {imp}",
                )

    # 5. Verify file-level internal DAG acyclicity within ObservationalChannels and ConstructiveSynthesis
    file_graph: dict[str, set[str]] = {}
    for imp_map in (oc_imps, cs_imps):
        for rel_path, imps in imp_map.items():
            mod_name = rel_path[:-5].replace("/", ".")
            file_graph[mod_name] = set()
            for imp in imps:
                file_graph[mod_name].add(imp)
    # Restrict to edges whose target is also in file_graph
    local_file_graph = {
        m: {t for t in tgts if t in file_graph}
        for m, tgts in file_graph.items()
    }
    file_cycles = detect_cycles(local_file_graph)
    require(not file_cycles, f"File-level import cycle detected: {file_cycles}")

    # 6. Verify module_checker strict/legacy scan + zero sorry/axiom + exact abbrev forwarding
    mc_scans = verify_module_checker_scans(repo_root)
    oc_pub = mc_scans["ObservationalChannels"]["public_decl_map"]
    cs_pub = mc_scans["ConstructiveSynthesis"]["public_decl_map"]

    # Check all 18 folded declarations exist as `abbrev` and point to exact upstream target
    all_folded = RANK5_FOLDED + RANK9_FOLDED + BONUS_FOLDED
    for entry in all_folded:
        qname = entry["qualified"]
        f_path = repo_root / entry["file"]
        src = f_path.read_text(encoding="utf-8")
        pub_map = oc_pub if entry["rank"] == "rank_5" else cs_pub
        require(qname in pub_map, f"Folded declaration missing from public AST scan: {qname}")
        require(
            pub_map[qname] == "abbrev",
            f"Expected {qname} to be folded to 'abbrev', got {pub_map[qname]!r}",
        )
        require(
            entry["upstream"] in src,
            f"Expected upstream reference {entry['upstream']} in {entry['file']}",
        )

    # Check preserved ObservationalFidelity public exports (for 14+ callers + UFOLD1)
    for ename in PRESERVED_OBSERVATIONAL_FIDELITY_EXPORTS:
        require(
            ename in oc_pub,
            f"Preserved ObservationalFidelity public name missing: {ename}",
        )

    # Check WaldChernoffDetectionWitnesses local proof adjustments reference ProbabilityCore.bernWeight & binaryKL
    wald_wit_text = (
        lean_root / "constructive-synthesis/ConstructiveSynthesis/WaldChernoffDetectionWitnesses.lean"
    ).read_text(encoding="utf-8")
    require("ProbabilityCore.bernWeight" in wald_wit_text, "WaldChernoffDetectionWitnesses missing ProbabilityCore.bernWeight unfold")
    require("ProbabilityCore.binaryKL" in wald_wit_text, "WaldChernoffDetectionWitnesses missing ProbabilityCore.binaryKL unfold")

    # 7. Verify exact non-abbrev duplicate overlap drops to 0 across all 3 pairs
    oc_pc_overlap = sorted(set(oc_non_abbrev) & set(pc_non_abbrev))
    cs_pc_overlap = sorted(set(cs_non_abbrev) & set(pc_non_abbrev))
    cs_os_overlap = sorted(set(cs_non_abbrev) & set(os_non_abbrev))
    oc_cs_overlap = sorted(set(oc_non_abbrev) & set(cs_non_abbrev))

    require(len(oc_pc_overlap) == 0, f"Residual ObservationalChannels <-> ProbabilityCore non-abbrev overlap: {oc_pc_overlap}")
    require(len(cs_pc_overlap) == 0, f"Residual ConstructiveSynthesis <-> ProbabilityCore non-abbrev overlap: {cs_pc_overlap}")
    require(len(cs_os_overlap) == 0, f"Residual ConstructiveSynthesis <-> OperationalSpace non-abbrev overlap: {cs_os_overlap}")
    require(len(oc_cs_overlap) == 0, f"Residual ObservationalChannels <-> ConstructiveSynthesis non-abbrev overlap: {oc_cs_overlap}")

    # 8. DualGluing ownership check
    dual_gluing_note = verify_dual_gluing_ownership(repo_root)

    # Strip large internal decl maps from emitted JSON summary
    mc_summary = {
        k: {sk: sv for sk, sv in v.items() if sk != "public_decl_map"}
        for k, v in mc_scans.items()
    }

    report: dict[str, Any] = {
        "schema_version": 1,
        "wave": "UFOLD2_Wave_A1_ufold2_prob",
        "audit_mode": "EXACT_LEAN=0_static_stdlib",
        "lean_build_status": "pending_slot10_solo_j1_lean_build",
        "status": "passed",
        "owned_lean_packages": [
            "ObservationalChannels",
            "ConstructiveSynthesis",
        ],
        "dual_gluing_disjointness": dual_gluing_note,
        "dag_verification": {
            "package_edges": {k: sorted(v) for k, v in sorted(pkg_graph.items())},
            "package_cycles": pkg_cycles,
            "file_cycles": file_cycles,
            "zero_axiom_reflective_capture_isolated": True,
        },
        "overlap_reduction": {
            "ObservationalChannels_vs_ProbabilityCore": {
                "rank": 5,
                "before_non_abbrev_shared": 10,
                "after_non_abbrev_shared": len(oc_pc_overlap),
                "delta": -10,
                "residual_decls": oc_pc_overlap,
            },
            "ConstructiveSynthesis_vs_ProbabilityCore": {
                "rank": 9,
                "before_non_abbrev_shared": 7,
                "after_non_abbrev_shared": len(cs_pc_overlap),
                "delta": -7,
                "residual_decls": cs_pc_overlap,
            },
            "ConstructiveSynthesis_vs_OperationalSpace": {
                "rank": "bonus_real_scale",
                "before_non_abbrev_shared": 1,
                "after_non_abbrev_shared": len(cs_os_overlap),
                "delta": -1,
                "residual_decls": cs_os_overlap,
            },
            "ObservationalChannels_vs_ConstructiveSynthesis": {
                "before_non_abbrev_shared": 0,
                "after_non_abbrev_shared": len(oc_cs_overlap),
                "delta": 0,
                "residual_decls": oc_cs_overlap,
            },
            "total_folded_non_abbrev_decls": len(all_folded),
        },
        "folded_declarations": list(all_folded),
        "preserved_public_exports_checked": list(PRESERVED_OBSERVATIONAL_FIDELITY_EXPORTS),
        "module_checker_static_scans": mc_summary,
        "unfolded_or_deferred_items": [
            {
                "item": "DualGluing (Ranks 4 & 6)",
                "reason": "DualGluing has srcDir = 'consequence-duality' in lakefile.toml (no lean/dual-gluing/ directory exists). consequence-duality/ is exclusively owned and already folded by UFOLD1 (order: 214, Slot 7).",
                "action": "Strictly untouched by ufold2-prob; rebase UFOLD2 onto post-UFOLD1 main before Solo -j 1 Slot 10.",
            },
            {
                "item": "Verification receipt refresh (observational-channels-verification.json, constructive-synthesis-verification.json)",
                "reason": "Phase 1 is strictly EXACT_LEAN=0 (zero lean/lake invocations).",
                "action": "Deferred to Solo -j 1 Slot 10 build.",
            },
        ],
    }

    serialized = json.dumps(report, indent=2, ensure_ascii=False) + "\n"
    check_no_host_home_literal(serialized, "prob_fold_report.json")
    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Static verifier for UFOLD2 Wave A1 (ufold2-prob).")
    parser.add_argument(
        "--output",
        default=DEFAULT_REPORT_REL,
        help="Repo-relative path to write prob_fold_report.json.",
    )
    parser.add_argument(
        "--no-write",
        action="store_true",
        help="Run verification without writing the report file.",
    )
    parser.add_argument(
        "--summary",
        action="store_true",
        help="Print compact JSON summary to stdout.",
    )
    args = parser.parse_args(argv)

    repo_root = repo_root_from_script()
    report = verify_ufold2_prob(repo_root)
    serialized = json.dumps(report, indent=2, ensure_ascii=False) + "\n"
    check_no_host_home_literal(serialized, "prob_fold_report.json")

    if not args.no_write:
        out_path = Path(args.output)
        if not out_path.is_absolute():
            out_path = repo_root / out_path
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(serialized, encoding="utf-8")

    if args.summary:
        print(
            json.dumps(
                {
                    "status": report["status"],
                    "total_folded_non_abbrev_decls": report["overlap_reduction"]["total_folded_non_abbrev_decls"],
                    "oc_vs_pc_after": report["overlap_reduction"]["ObservationalChannels_vs_ProbabilityCore"]["after_non_abbrev_shared"],
                    "cs_vs_pc_after": report["overlap_reduction"]["ConstructiveSynthesis_vs_ProbabilityCore"]["after_non_abbrev_shared"],
                    "cs_vs_os_after": report["overlap_reduction"]["ConstructiveSynthesis_vs_OperationalSpace"]["after_non_abbrev_shared"],
                    "python_optimize": not __debug__,
                },
                indent=2,
            )
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
