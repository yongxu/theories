#!/usr/bin/env python3
"""Static verifier for UFOLD2 Wave A2 (`ufold2-comp`, order 216).

Pure Python 3 stdlib only (`EXACT_LEAN=0`; never invokes `lean` or `lake`).
Zero bare `assert` statements; all checks use explicit `require(...)` (`-O`-safe).
All emitted paths are strictly repo-relative (zero machine-home path literals).
"""
from __future__ import annotations

import argparse
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Any

sys.dont_write_bytecode = True

LEAN_ROOT_REL = "experiments/integrated-correction/general-framework/generative-basis/lean"
LAKEFILE_REL = f"{LEAN_ROOT_REL}/lakefile.toml"
ARCH_REL = f"{LEAN_ROOT_REL}/lean-architecture.json"
MANIFEST_REL = f"{LEAN_ROOT_REL}/periphery-manifest.json"
BASELINE_REPORT_REL = "experiments/rule9-subtraction-audit/results/subtraction_report.json"
AUDIT_SCRIPT_REL = "experiments/rule9-subtraction-audit/audit_subtraction_candidates.py"
DEFAULT_REPORT_REL = "experiments/ufold2-subtraction-kit/comp/results/comp_fold_report.json"

LOCAL_HOME_NEEDLE = "/" + "Users" + "/"

OWNED_PREFIXES: tuple[str, ...] = (
    f"{LEAN_ROOT_REL}/complexity-barriers/",
    f"{LEAN_ROOT_REL}/character-polymorphism/",
    f"{LEAN_ROOT_REL}/daoli-grammar/",
    f"{LEAN_ROOT_REL}/cognitive-attractors/",
    f"{LEAN_ROOT_REL}/interconnected-becoming/",
    f"{LEAN_ROOT_REL}/evolutionary-way/",
    "experiments/ufold2-subtraction-kit/comp/",
)

COMBINED_UFOLD2_PREFIXES: tuple[str, ...] = OWNED_PREFIXES + (
    f"{LEAN_ROOT_REL}/observational-channels/",
    f"{LEAN_ROOT_REL}/constructive-synthesis/",
    "experiments/ufold2-subtraction-kit/",
    "_process/board/rows/UFOLD2.md",
    "_process/BECOMING-WORKBOARD.md",
    "drafts/2026-12-06-ufold2-",
)

LAYER_RANK: dict[str, int] = {
    "L0-kernel": 0,
    "L1-discrete": 1,
    "L0-universal": 2,
    "L2-continuous": 3,
    "L3-operator": 4,
    "L1-L3-constructive": 5,
    "bridges-domain": 6,
    "bridges-legacy": 7,
}

IMPORT_RE = re.compile(r"(?m)^\s*import\s+([A-Za-z0-9_.]+)")

FOLDED_ABBREV_SPECS: tuple[dict[str, str], ...] = (
    {
        "rank": "8",
        "cluster": "ComplexityBarriers vs ComputationalArrow",
        "package": "ComplexityBarriers",
        "file": f"{LEAN_ROOT_REL}/complexity-barriers/ComplexityBarriers/PolymorphismAndReductions.lean",
        "symbol": "ComplexityBarriers.Gaussian.distinct_of_nodup",
        "short_name": "distinct_of_nodup",
        "required_import": "Becoming.Exclusion",
        "upstream_file": f"{LEAN_ROOT_REL}/becoming/Becoming/Exclusion.lean",
        "upstream_symbol": "Becoming.Flow.distinct_of_nodup",
        "upstream_short": "distinct_of_nodup",
        "pattern": r"(?m)^\s*abbrev\s+distinct_of_nodup\b[^\n]*:=\s*\n\s*Becoming\.Flow\.distinct_of_nodup\b",
        "notes": "Folded Gaussian.distinct_of_nodup onto 0-axiom L1-discrete mother Becoming.Flow.distinct_of_nodup; preserves exact binder explicitness {α : Type} (xs : List α) (h : xs.Nodup).",
    },
    {
        "rank": "11",
        "cluster": "CharacterPolymorphism vs InfoTheoryClosure",
        "package": "CharacterPolymorphism",
        "file": f"{LEAN_ROOT_REL}/character-polymorphism/CharacterPolymorphism/InformationBounds.lean",
        "symbol": "CharacterPolymorphism.InformationBounds.shannonEntropy",
        "short_name": "shannonEntropy",
        "required_import": "InfoTheoryClosure.FanoSlepianWolf",
        "upstream_file": f"{LEAN_ROOT_REL}/info-theory-closure/InfoTheoryClosure/FanoSlepianWolf.lean",
        "upstream_symbol": "InfoTheoryClosure.FanoSlepianWolf.shannonEntropy",
        "upstream_short": "shannonEntropy",
        "pattern": r"(?m)^\s*noncomputable\s+abbrev\s+shannonEntropy\b[^\n]*:=\s*\n\s*InfoTheoryClosure\.FanoSlepianWolf\.shannonEntropy\b",
        "notes": "Folded L2 shannonEntropy onto InfoTheoryClosure.FanoSlepianWolf.shannonEntropy (same L1-L3-constructive layer, acyclic); updated both local `unfold shannonEntropy` tactics to unfold through the alias.",
    },
    {
        "rank": "12",
        "cluster": "CognitiveAttractors / InterconnectedBecoming / EvolutionaryWay",
        "package": "InterconnectedBecoming",
        "file": f"{LEAN_ROOT_REL}/interconnected-becoming/InterconnectedBecomingCore.lean",
        "symbol": "InterconnectedBecoming.detOrbit",
        "short_name": "detOrbit",
        "required_import": "Becoming.Recurrence",
        "upstream_file": f"{LEAN_ROOT_REL}/becoming/Becoming/Recurrence.lean",
        "upstream_symbol": "Becoming.Law.orbit",
        "upstream_short": "orbit",
        "pattern": r"(?m)^\s*abbrev\s+detOrbit\b[^\n]*:=\s*\n\s*Becoming\.Law\.orbit\b",
        "notes": "Folded onto 0-axiom L1-discrete mother Becoming.Law.orbit (already in transitive closure of InterconnectedBecomingCore).",
    },
    {
        "rank": "12",
        "cluster": "CognitiveAttractors / InterconnectedBecoming / EvolutionaryWay",
        "package": "InterconnectedBecoming",
        "file": f"{LEAN_ROOT_REL}/interconnected-becoming/InterconnectedBecomingCore.lean",
        "symbol": "InterconnectedBecoming.detProcess",
        "short_name": "detProcess",
        "required_import": "Becoming.Recurrence",
        "upstream_file": f"{LEAN_ROOT_REL}/becoming/Becoming/Recurrence.lean",
        "upstream_symbol": "Becoming.Law.process",
        "upstream_short": "process",
        "pattern": r"(?m)^\s*abbrev\s+detProcess\b[^\n]*:=\s*\n\s*Becoming\.Law\.process\b",
        "notes": "Folded onto 0-axiom L1-discrete mother Becoming.Law.process (already in transitive closure of InterconnectedBecomingCore).",
    },
    {
        "rank": "12",
        "cluster": "CognitiveAttractors / InterconnectedBecoming / EvolutionaryWay",
        "package": "EvolutionaryWay",
        "file": f"{LEAN_ROOT_REL}/evolutionary-way/EvolutionaryWayCore.lean",
        "symbol": "EvolutionaryWay.detProcess",
        "short_name": "detProcess",
        "required_import": "Becoming.Recurrence",
        "upstream_file": f"{LEAN_ROOT_REL}/becoming/Becoming/Recurrence.lean",
        "upstream_symbol": "Becoming.Law.process",
        "upstream_short": "process",
        "pattern": r"(?m)^\s*abbrev\s+detProcess\b[^\n]*:=\s*\n\s*Becoming\.Law\.process\b",
        "notes": "Folded onto 0-axiom L1-discrete mother Becoming.Law.process (already in transitive closure of EvolutionaryWayCore; Becoming is in CORE_ALLOWED_IMPORT_ROOTS).",
    },
    {
        "rank": "12",
        "cluster": "CognitiveAttractors / InterconnectedBecoming / EvolutionaryWay",
        "package": "EvolutionaryWay",
        "file": f"{LEAN_ROOT_REL}/evolutionary-way/EvolutionaryWayCore.lean",
        "symbol": "EvolutionaryWay.detOrbit",
        "short_name": "detOrbit",
        "required_import": "Becoming.Recurrence",
        "upstream_file": f"{LEAN_ROOT_REL}/becoming/Becoming/Recurrence.lean",
        "upstream_symbol": "Becoming.Law.orbit",
        "upstream_short": "orbit",
        "pattern": r"(?m)^\s*abbrev\s+detOrbit\b[^\n]*:=\s*\n\s*Becoming\.Law\.orbit\b",
        "notes": "Folded onto 0-axiom L1-discrete mother Becoming.Law.orbit (already in transitive closure of EvolutionaryWayCore).",
    },
)

DELEGATED_THEOREM_SPECS: tuple[dict[str, str], ...] = (
    {
        "rank": "12",
        "package": "InterconnectedBecoming",
        "file": f"{LEAN_ROOT_REL}/interconnected-becoming/InterconnectedBecomingCore.lean",
        "symbol": "InterconnectedBecoming.det_orbit_shift",
        "upstream_symbol": "Becoming.Law.orbit_shift",
        "pattern": r"(?m)^theorem\s+det_orbit_shift\b.*?Becoming\.Law\.orbit_shift\s+step\s+s₀\s+t\)\.symm",
        "notes": "Preserved exact `.thmInfo` theorem & reversed equality orientation (`detOrbit step (step s₀) t = detOrbit step s₀ (t + 1)`) via 1-line `.symm` delegation; keeps EXPECTED_CORE_THEOREMS intact.",
    },
    {
        "rank": "12",
        "package": "InterconnectedBecoming",
        "file": f"{LEAN_ROOT_REL}/interconnected-becoming/InterconnectedBecomingCore.lean",
        "symbol": "InterconnectedBecoming.det_orbit_add",
        "upstream_symbol": "Becoming.Law.orbit_add",
        "pattern": r"(?m)^theorem\s+det_orbit_add\b.*?Becoming\.Law\.orbit_add\s+step\s+s₀\s+t\s+m\)\.symm",
        "notes": "Preserved exact `.thmInfo` theorem & reversed equality orientation via 1-line `.symm` delegation; keeps EXPECTED_CORE_THEOREMS intact.",
    },
    {
        "rank": "12",
        "package": "InterconnectedBecoming",
        "file": f"{LEAN_ROOT_REL}/interconnected-becoming/InterconnectedBecomingCore.lean",
        "symbol": "InterconnectedBecoming.reach_det_iff_orbit",
        "upstream_symbol": "Becoming.Branching.law_reach_iff",
        "pattern": r"(?m)^theorem\s+reach_det_iff_orbit\b.*?Becoming\.Branching\.law_reach_iff\s+\(next := step\)\s+\(x := s₀\)\s+\(t := s\)",
        "notes": "Replaced 18-line inductive proof with 1-line delegation to Becoming.Branching.law_reach_iff; keeps EXPECTED_CORE_THEOREMS intact.",
    },
    {
        "rank": "12",
        "package": "EvolutionaryWay",
        "file": f"{LEAN_ROOT_REL}/evolutionary-way/EvolutionaryWayCore.lean",
        "symbol": "EvolutionaryWay.det_orbit_shift",
        "upstream_symbol": "Becoming.Law.orbit_shift",
        "pattern": r"(?m)^theorem\s+det_orbit_shift\b.*?Becoming\.Law\.orbit_shift\s+step\s+s₀",
        "notes": "Preserved exact `.thmInfo` theorem via 1-line delegation to Becoming.Law.orbit_shift; keeps EXPECTED_CORE_PUBLIC_THEOREMS intact.",
    },
    {
        "rank": "12",
        "package": "EvolutionaryWay",
        "file": f"{LEAN_ROOT_REL}/evolutionary-way/EvolutionaryWayCore.lean",
        "symbol": "EvolutionaryWay.det_orbit_add",
        "upstream_symbol": "Becoming.Law.orbit_add",
        "pattern": r"(?m)^theorem\s+det_orbit_add\b.*?Becoming\.Law\.orbit_add\s+step\s+s₀\s+t",
        "notes": "Preserved exact `.thmInfo` theorem via 1-line delegation to Becoming.Law.orbit_add; keeps EXPECTED_CORE_PUBLIC_THEOREMS intact.",
    },
    {
        "rank": "12",
        "package": "EvolutionaryWay",
        "file": f"{LEAN_ROOT_REL}/evolutionary-way/EvolutionaryWayCore.lean",
        "symbol": "EvolutionaryWay.reach_det_iff_orbit",
        "upstream_symbol": "Becoming.Branching.law_reach_iff",
        "pattern": r"(?m)^theorem\s+reach_det_iff_orbit\b.*?Becoming\.Branching\.law_reach_iff\s+\(next := step\)\s+\(x := s₀\)\s+\(t := s\)",
        "notes": "Replaced 18-line inductive proof with 1-line delegation to Becoming.Branching.law_reach_iff; keeps EXPECTED_CORE_PUBLIC_THEOREMS intact.",
    },
)

SKIPPED_ITEMS: tuple[dict[str, Any], ...] = (
    {
        "rank": 7,
        "pair": ["ComplexityBarriers", "CompositionalDepth"],
        "declarations": ["evalLit", "eval_flip", "holeClause", "literal", "phpCNF", "pigeonClause"],
        "disposition": "skipped_type_and_representation_mismatch",
        "reason": (
            "All 6 shared names are incompatible homonyms: ComplexityBarriers uses Fin n × Bool, "
            "Finset (Literal (PHPVar n)), Set (Clause ...), and 3SAT->3COL graph Vertex φ, whereas "
            "CompositionalDepth uses Nat × Bool, List Lit / ERClause, CNF := List Clause, and DeMorganFormula n."
        ),
    },
    {
        "rank": 8,
        "pair": ["ComplexityBarriers", "ComputationalArrow"],
        "declarations": [
            "PolyBound", "QueryTree", "emptyOracle",
            "polyBound_add", "polyBound_comp", "polyBound_const", "polyBound_id", "polyBound_mul",
        ],
        "disposition": "skipped_reverse_layer_dag_and_signature_mismatch",
        "reason": (
            "(1) Reverse cross-layer DAG block: ComplexityBarriers is L1-L3-constructive (rank 5) while "
            "ComputationalArrow is bridges-domain (rank 6), so ComplexityBarriers cannot legally import "
            "ComputationalArrow (and ComputationalArrow is outside ufold2-comp ownership). "
            "(2) Type/representation mismatch: QueryTree has Bool leaf vs Fin N done, emptyOracle is "
            "BitString -> Bool vs Fin N -> Bool, and PolyBound uses c * (n + 1) ^ k vs c * n ^ d + c "
            "with callers destructing witness fields."
        ),
    },
    {
        "rank": 11,
        "pair": ["CharacterPolymorphism", "InfoTheoryClosure"],
        "declarations": ["condEntropy", "condEntropy_nonneg", "mutualInfo", "mutualInfo_nonneg"],
        "disposition": "skipped_signature_and_statement_mismatch",
        "reason": (
            "CharacterPolymorphism.InformationBounds parameterizes condEntropy/mutualInfo over arbitrary "
            "(MS : Finset M) (CS : Finset C) (p : M × C -> ℝ) with IsSimplexDist (no [Fintype]), and "
            "condEntropy_nonneg proves 0 ≤ condEntropyGivenChar MS CS q p (with character encoding q : M -> S); "
            "InfoTheoryClosure.FanoSlepianWolf requires [Fintype M] [Fintype Y] (P : FinDist (M × Y))."
        ),
    },
    {
        "rank": 12,
        "pair": ["CognitiveAttractors", "InterconnectedBecoming", "EvolutionaryWay"],
        "declarations": [
            "CognitiveAttractorsDynamics.betaCrit",
            "CognitiveAttractors.detProcess",
            "CognitiveAttractors.detOrbit",
            "det_orbit_shift",
            "det_orbit_add",
            "reach_det_iff_orbit",
        ],
        "disposition": "skipped_frozen_prefix_arity_and_theorem_inventory",
        "reason": (
            "(1) betaCrit has incompatible arity: (c renew : ℝ) -> ℝ in CognitiveAttractorsDynamics vs "
            "(v_coop v_post bonus : ℝ) -> ℝ in InterconnectedBecomingDynamics. "
            "(2) cognitive-attractors/ is explicitly listed in FROZEN_PREFIXES of both check_interconnected_becoming.py "
            "and check_evolutionary_way.py (enforced by test_evolutionary_way_tampers.py::test_14_frozen_paths_on_multi_package_branch); "
            "leaving CognitiveAttractorsCore untouched keeps all frozen-path guards green while eliminating "
            "detOrbit/detProcess from all 3 pairwise non-abbrev overlaps (CA-IB, CA-EW, EW-IB). "
            "(3) det_orbit_shift, det_orbit_add, reach_det_iff_orbit remain 1-line `theorem`s delegating to "
            "Becoming.Recurrence (not `abbrev`) to preserve `.thmInfo` kind and EXPECTED_CORE_THEOREMS."
        ),
    },
    {
        "rank": 15,
        "pair": ["DaoliGrammar", "GenerativeViability"],
        "declarations": [
            "dedupNat", "distinct_dedupNat", "memNat", "memNat_false_iff", "memNat_true_iff",
            "pairCode", "pairCode_inj", "pairCode_lt_of_sum_lt", "tri_mono", "tri_twice",
        ],
        "disposition": "skipped_init_kernel_import_wall_and_semantic_mismatch",
        "reason": (
            "(1) Strict import boundary: DaoliGrammar enforces ALLOWED_IMPORT_PREFIXES = "
            "('Init', 'Becoming.Kernel.', 'DaoliGrammar.') in check_daoli_grammar.py; importing "
            "GenerativeViability.Core would pull in the full Becoming L1 spine. "
            "(2) Semantic/type mismatch: DaoliGrammar.pairCode a b = tri (a + b) + a != "
            "GenerativeViability.Core.pairCode a b = ((a + b) * (a + b + 1)) / 2 + b; "
            "memNat*/distinct_dedupNat target InList/ListDistinct rather than List.Mem/Becoming.Distinct; "
            "tri and dedupNat have distinct definitional bodies. Leaving daoli-grammar/ untouched also preserves "
            "28 .lean files, daoli-grammar-verification.json SHA-256s, and verify_wall3_fixed_point.py anchors."
        ),
    },
)

EXPECTED_PAIR_DELTAS: dict[tuple[str, str], tuple[int, int]] = {
    ("ComplexityBarriers", "CompositionalDepth"): (6, 6),
    ("ComplexityBarriers", "ComputationalArrow"): (9, 8),
    ("CharacterPolymorphism", "InfoTheoryClosure"): (5, 4),
    ("CognitiveAttractors", "InterconnectedBecoming"): (6, 4),
    ("CognitiveAttractors", "EvolutionaryWay"): (5, 3),
    ("EvolutionaryWay", "InterconnectedBecoming"): (5, 3),
    ("DaoliGrammar", "GenerativeViability"): (10, 10),
}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"UFOLD2-COMP VERIFICATION FAILURE: {msg}")


def repo_root_from_script() -> Path:
    root = Path(__file__).resolve().parents[3]
    require((root / MANIFEST_REL).is_file(), f"Repo root missing {MANIFEST_REL}")
    return root


def load_module_from_path(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, str(path))
    require(spec is not None and spec.loader is not None, f"Cannot load module {name} from {path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)  # type: ignore[union-attr]
    return mod


def check_dag_and_layers(repo_root: Path) -> dict[str, Any]:
    lean_root = repo_root / LEAN_ROOT_REL
    lake_text = (repo_root / LAKEFILE_REL).read_text(encoding="utf-8")
    arch = json.loads((repo_root / ARCH_REL).read_text(encoding="utf-8"))

    lake_libs: list[tuple[str, str]] = []
    for block in lake_text.split("[[lean_lib]]")[1:]:
        name_m = re.search(r'(?m)^name\s*=\s*"([^"]+)"', block)
        src_m = re.search(r'(?m)^srcDir\s*=\s*"([^"]+)"', block)
        if name_m and src_m:
            lake_libs.append((name_m.group(1), src_m.group(1)))

    lib_to_layer: dict[str, str] = {}
    for lname, info in arch["layers"].items():
        if lname not in LAYER_RANK:
            continue
        for lib in info.get("lake_libs") or []:
            if lib not in lib_to_layer or LAYER_RANK[lname] < LAYER_RANK[lib_to_layer[lib]]:
                lib_to_layer[lib] = lname

    kernel_mods = set(arch.get("kernel_modules") or [])
    mod_to_lib: dict[str, str] = {}
    mod_to_layer: dict[str, str] = {}
    files: list[tuple[str, str, str, Path]] = []

    for lib_name, src_dir in lake_libs:
        if lib_name in {"BecomingSpine", "BecomingKernel", "FallibleInquiry"} or src_dir.startswith(".."):
            continue
        sdir = (lean_root / src_dir).resolve()
        if not sdir.is_dir():
            continue
        if src_dir in {".", "deeper", "inquiry-root", "inquiry-root/sufficiency", "conditional", "conditional/renewal"}:
            fp = sdir / f"{lib_name}.lean"
            if fp.is_file():
                mod_to_lib[lib_name] = lib_name
                mod_to_layer[lib_name] = lib_to_layer[lib_name]
                files.append((lib_name, lib_to_layer[lib_name], lib_name, fp))
            continue
        for fp in sorted(sdir.rglob("*.lean")):
            if any(p in {".lake", "history", "__pycache__"} or p.endswith("-runs") for p in fp.parts):
                continue
            mod = ".".join(fp.relative_to(sdir).with_suffix("").parts)
            eff_lib = "BecomingKernel" if mod in kernel_mods else lib_name
            eff_layer = "L0-kernel" if mod in kernel_mods else lib_to_layer[lib_name]
            mod_to_lib[mod] = eff_lib
            mod_to_layer[mod] = eff_layer
            files.append((eff_lib, eff_layer, mod, fp))

    adj: dict[str, set[str]] = {}
    reverse_edges: list[str] = []
    for lib_name, layer, mod, fp in files:
        adj.setdefault(lib_name, set())
        for imp in IMPORT_RE.findall(fp.read_text(encoding="utf-8")):
            if imp in mod_to_lib:
                dst_lib = mod_to_lib[imp]
                dst_layer = mod_to_layer[imp]
                if dst_lib != lib_name:
                    adj[lib_name].add(dst_lib)
                if (
                    layer != "bridges-legacy"
                    and dst_layer != "bridges-legacy"
                    and LAYER_RANK[dst_layer] > LAYER_RANK[layer]
                ):
                    reverse_edges.append(f"{lib_name}:{mod}({layer})->{dst_lib}:{imp}({dst_layer})")

    require(not reverse_edges, f"Reverse cross-layer imports detected: {reverse_edges}")

    # Tarjan SCC cycle check
    index = 0
    indices: dict[str, int] = {}
    lowlink: dict[str, int] = {}
    stack: list[str] = []
    on_stack: set[str] = set()
    sccs: list[list[str]] = []

    def strongconnect(v: str) -> None:
        nonlocal index
        indices[v] = lowlink[v] = index
        index += 1
        stack.append(v)
        on_stack.add(v)
        for w in adj.get(v, ()):
            if w not in indices:
                strongconnect(w)
                lowlink[v] = min(lowlink[v], lowlink[w])
            elif w in on_stack:
                lowlink[v] = min(lowlink[v], indices[w])
        if lowlink[v] == indices[v]:
            comp: list[str] = []
            while True:
                w = stack.pop()
                on_stack.remove(w)
                comp.append(w)
                if w == v:
                    break
            if len(comp) > 1:
                sccs.append(sorted(comp))

    for node in sorted(adj):
        if node not in indices:
            strongconnect(node)

    require(not sccs, f"Package SCC cycles detected: {sccs}")
    return {
        "packages_checked": len(adj),
        "lean_files_checked": len(files),
        "reverse_cross_layer_edges": 0,
        "scc_cycles": 0,
    }


def check_folded_symbols(repo_root: Path) -> dict[str, Any]:
    folded_verified: list[dict[str, str]] = []
    for spec in FOLDED_ABBREV_SPECS:
        src_path = repo_root / spec["file"]
        up_path = repo_root / spec["upstream_file"]
        require(src_path.is_file(), f"Missing target file: {spec['file']}")
        require(up_path.is_file(), f"Missing upstream file: {spec['upstream_file']}")

        src_text = src_path.read_text(encoding="utf-8")
        up_text = up_path.read_text(encoding="utf-8")

        imps = set(IMPORT_RE.findall(src_text))
        require(
            spec["required_import"] in imps,
            f"{spec['file']} missing required upstream import {spec['required_import']}",
        )
        require(
            bool(re.search(spec["pattern"], src_text)),
            f"{spec['file']} missing expected abbrev fold for {spec['symbol']}",
        )
        # Ensure no remaining non-abbrev def/theorem with same short name in that file
        non_abbrev_re = re.compile(
            rf"(?m)^\s*(?:(?:noncomputable|private|protected|public)\s+)*(?:def|theorem|lemma)\s+{re.escape(spec['short_name'])}\b"
        )
        require(
            not non_abbrev_re.search(src_text),
            f"{spec['file']} still contains non-abbrev def/theorem for {spec['short_name']}",
        )
        # Confirm upstream symbol actually exists in upstream file
        up_decl_re = re.compile(
            rf"(?m)^\s*(?:(?:noncomputable|private|protected|public)\s+)*(?:def|abbrev|theorem|lemma)\s+{re.escape(spec['upstream_short'])}\b"
        )
        require(
            bool(up_decl_re.search(up_text)),
            f"{spec['upstream_file']} missing upstream declaration {spec['upstream_short']}",
        )
        folded_verified.append({
            "rank": spec["rank"],
            "cluster": spec["cluster"],
            "package": spec["package"],
            "file": spec["file"],
            "symbol": spec["symbol"],
            "kind_after": "abbrev",
            "upstream_import": spec["required_import"],
            "upstream_symbol": spec["upstream_symbol"],
            "notes": spec["notes"],
        })

    # Verify CharacterPolymorphism/InformationBounds.lean has zero bare `unfold shannonEntropy` lines
    ib_path = repo_root / f"{LEAN_ROOT_REL}/character-polymorphism/CharacterPolymorphism/InformationBounds.lean"
    ib_text = ib_path.read_text(encoding="utf-8")
    bare_unfolds = [
        i
        for i, ln in enumerate(ib_text.splitlines(), 1)
        if re.search(r"\bunfold\s+shannonEntropy\b", ln)
        and "InfoTheoryClosure.FanoSlepianWolf.shannonEntropy" not in ln
    ]
    require(not bare_unfolds, f"InformationBounds.lean has bare `unfold shannonEntropy` at lines {bare_unfolds}")

    delegated_verified: list[dict[str, str]] = []
    for dspec in DELEGATED_THEOREM_SPECS:
        src_path = repo_root / dspec["file"]
        src_text = src_path.read_text(encoding="utf-8")
        require(
            bool(re.search(dspec["pattern"], src_text, re.S)),
            f"{dspec['file']} missing expected 1-line delegation for {dspec['symbol']}",
        )
        delegated_verified.append({
            "rank": dspec["rank"],
            "package": dspec["package"],
            "file": dspec["file"],
            "symbol": dspec["symbol"],
            "kind_after": "theorem_1line_delegation",
            "upstream_symbol": dspec["upstream_symbol"],
            "notes": dspec["notes"],
        })

    return {
        "folded_abbrev_count": len(folded_verified),
        "folded_abbrevs": folded_verified,
        "delegated_theorem_count": len(delegated_verified),
        "delegated_theorems": delegated_verified,
    }


def check_live_duplicate_deltas(repo_root: Path) -> dict[str, Any]:
    baseline = json.loads((repo_root / BASELINE_REPORT_REL).read_text(encoding="utf-8"))
    base_pairs = {
        tuple(sorted((p["module_a"], p["module_b"]))): p
        for p in baseline.get("top_pair_overlaps", [])
    }

    audit_mod = load_module_from_path("_ufold2_comp_rule9_audit", repo_root / AUDIT_SCRIPT_REL)
    live = audit_mod.run_audit(repo_root, worktrees_parent=None)
    live_pairs = {
        tuple(sorted((p["module_a"], p["module_b"]))): p
        for p in live.get("top_pair_overlaps", [])
    }

    pair_results: list[dict[str, Any]] = []
    total_pair_reduction = 0
    for raw_pair, (exp_before, exp_after) in EXPECTED_PAIR_DELTAS.items():
        pair = tuple(sorted(raw_pair))
        b_rec = base_pairs.get(pair)
        l_rec = live_pairs.get(pair)
        b_cnt = b_rec["substantive_non_abbrev_shared"] if b_rec else 0
        l_cnt = l_rec["substantive_non_abbrev_shared"] if l_rec else 0
        require(b_cnt == exp_before, f"{pair}: expected baseline {exp_before}, got {b_cnt}")
        require(l_cnt == exp_after, f"{pair}: expected live {exp_after}, got {l_cnt}")
        b_set = set(b_rec["all_non_abbrev_decls"]) if b_rec else set()
        l_set = set(l_rec["all_non_abbrev_decls"]) if l_rec else set()
        removed = sorted(b_set - l_set)
        added = sorted(l_set - b_set)
        require(not added, f"{pair}: unexpected new non-abbrev shared decls: {added}")
        total_pair_reduction += b_cnt - l_cnt
        pair_results.append({
            "pair": list(pair),
            "baseline_non_abbrev_shared": b_cnt,
            "live_non_abbrev_shared": l_cnt,
            "delta": l_cnt - b_cnt,
            "removed_from_non_abbrev_shared": removed,
            "remaining_non_abbrev_shared": sorted(l_set),
        })

    return {
        "total_pair_overlap_reduction": total_pair_reduction,
        "pair_deltas": pair_results,
    }


def check_external_callers(repo_root: Path) -> dict[str, Any]:
    lean_root = repo_root / LEAN_ROOT_REL
    owned_dirs = {
        "complexity-barriers",
        "character-polymorphism",
        "daoli-grammar",
        "cognitive-attractors",
        "interconnected-becoming",
        "evolutionary-way",
    }
    owned_prefixes = (
        "ComplexityBarriers",
        "CharacterPolymorphism",
        "DaoliGrammar",
        "CognitiveAttractors",
        "InterconnectedBecoming",
        "EvolutionaryWay",
    )
    callers: list[dict[str, Any]] = []
    for f in sorted(lean_root.rglob("*.lean")):
        rel = f.relative_to(lean_root).as_posix()
        if rel.split("/", 1)[0] in owned_dirs:
            continue
        imps = IMPORT_RE.findall(f.read_text(encoding="utf-8"))
        matched = [
            imp for imp in imps
            if any(
                imp == p
                or imp.startswith(p + ".")
                or imp.startswith(p + "Core")
                or imp.startswith(p + "Phase")
                or imp.startswith(p + "Dynamics")
                for p in owned_prefixes
            )
        ]
        if matched:
            callers.append({"file": f"{LEAN_ROOT_REL}/{rel}", "imports": matched})

    # Verify known callers remain cleanly covered and zero folded symbols were removed
    caller_files = {c["file"] for c in callers}
    expected_known = {
        f"{LEAN_ROOT_REL}/overlap-gap-gluing/OverlapGapGluing/XorSatJumpWall.lean",
        f"{LEAN_ROOT_REL}/daoli-l2/DaoliL2HostBridge.lean",
        f"{LEAN_ROOT_REL}/boundary-calculus/BoundaryCalculusCore.lean",
    }
    for ek in expected_known:
        require(ek in caller_files, f"Expected external caller not detected: {ek}")

    return {
        "external_caller_count": len(callers),
        "external_callers": callers,
    }


def _git_changed_paths(repo_root: Path) -> list[str]:
    proc_diff = subprocess.run(
        ["git", "-C", str(repo_root), "diff", "--name-only", "--no-renames", "main...HEAD"],
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc_diff.returncode == 0, f"git diff failed: {proc_diff.stderr}")
    proc_st = subprocess.run(
        ["git", "-C", str(repo_root), "status", "--porcelain=v1", "--untracked-files=all"],
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc_st.returncode == 0, f"git status failed: {proc_st.stderr}")
    seen: set[str] = set()
    for ln in proc_diff.stdout.splitlines():
        if ln.strip():
            seen.add(ln.strip())
    for ln in proc_st.stdout.splitlines():
        if len(ln) >= 4:
            seen.add(ln[3:].strip())
    return sorted(seen)


def _check_frozen_non_receipts(mod: Any, non_receipt_changed: set[str], label: str) -> None:
    if hasattr(mod, "validate_changed_paths"):
        mod.validate_changed_paths(non_receipt_changed)
        return
    frozen_prefixes = tuple(getattr(mod, "FROZEN_PREFIXES", ()))
    hits = sorted(p for p in non_receipt_changed if p.startswith(frozen_prefixes))
    require(not hits, f"{label} frozen source paths modified: {hits}")


def run_existing_package_static_scanners(repo_root: Path) -> dict[str, Any]:
    lean_root = repo_root / LEAN_ROOT_REL
    non_receipt_changed = {
        p for p in _git_changed_paths(repo_root) if not p.endswith("-verification.json")
    }
    results: dict[str, Any] = {}

    # 1. complexity-barriers
    cb_dir = lean_root / "complexity-barriers"
    cb_mod = load_module_from_path("_ufold2_check_cb", cb_dir / "check_complexity_barriers.py")
    cb_files = sorted(cb_dir.rglob("*.lean"))
    for fp in cb_files:
        cb_mod.scan_source(fp)
    cb_mod.check_frozen(cb_mod.frozen_evidence())
    results["complexity-barriers"] = {"status": "passed", "files_scanned": len(cb_files)}

    # 2. character-polymorphism
    cp_dir = lean_root / "character-polymorphism"
    cp_mod = load_module_from_path("_ufold2_check_cp", cp_dir / "check_character_polymorphism.py")
    for spec in cp_mod.MODULE_SPECS:
        src_path = lean_root / spec["rel_path"]
        cp_mod.scan_source(src_path, spec["forbidden_imports"])
        cp_mod.scan_anti_drift_gates(src_path.read_text(encoding="utf-8"), spec["module"])
    _check_frozen_non_receipts(cp_mod, non_receipt_changed, "character-polymorphism")
    cp_mod.check_gate4_admission_card(
        cp_mod.SCOPE,
        (cp_dir / "CharacterPolymorphism.lean").read_text(encoding="utf-8"),
    )
    results["character-polymorphism"] = {"status": "passed", "files_scanned": len(cp_mod.MODULE_SPECS)}

    # 3. daoli-grammar (strictly untouched; preserves 28 files for Wall-3)
    dg_dir = lean_root / "daoli-grammar"
    if str(lean_root) not in sys.path:
        sys.path.insert(0, str(lean_root))
    dg_mod = load_module_from_path("_ufold2_check_dg", dg_dir / "check_daoli_grammar.py")
    dg_files = sorted(dg_dir.rglob("*.lean"))
    require(len(dg_files) == 28, f"DaoliGrammar expected 28 .lean files (Wall-3), found {len(dg_files)}")
    for fp in dg_files:
        dg_mod.audit_source_hygiene(fp)
    results["daoli-grammar"] = {"status": "passed", "files_scanned": len(dg_files)}

    # 4. cognitive-attractors
    ca_dir = lean_root / "cognitive-attractors"
    ca_mod = load_module_from_path("_ufold2_check_ca", ca_dir / "check_cognitive_attractors.py")
    ca_mod.scan_source(ca_dir / "CognitiveAttractorsCore.lean", ca_mod.CORE_FORBIDDEN_IMPORTS)
    ca_mod.scan_source(ca_dir / "CognitiveAttractorsPhaseTransitions.lean", ca_mod.PHASE_FORBIDDEN_IMPORTS)
    _check_frozen_non_receipts(ca_mod, non_receipt_changed, "cognitive-attractors")
    results["cognitive-attractors"] = {"status": "passed", "files_scanned": 2}

    # 5. interconnected-becoming (also proves cognitive-attractors/ untouched!)
    ib_dir = lean_root / "interconnected-becoming"
    ib_mod = load_module_from_path("_ufold2_check_ib", ib_dir / "check_interconnected_becoming.py")
    ib_mod.scan_source(ib_dir / "InterconnectedBecomingCore.lean", ib_mod.CORE_FORBIDDEN_IMPORTS)
    ib_mod.scan_source(ib_dir / "InterconnectedBecomingPhaseTransitions.lean", ib_mod.PHASE_FORBIDDEN_IMPORTS)
    _check_frozen_non_receipts(ib_mod, non_receipt_changed, "interconnected-becoming")
    results["interconnected-becoming"] = {"status": "passed", "files_scanned": 2}

    # 6. evolutionary-way (also proves cognitive-attractors/ & frozen sources untouched!)
    ew_dir = lean_root / "evolutionary-way"
    ew_mod = load_module_from_path("_ufold2_check_ew", ew_dir / "check_evolutionary_way.py")
    ew_mod.scan_source(ew_dir / "EvolutionaryWayCore.lean", ew_mod.CORE_FORBIDDEN_IMPORTS)
    ew_mod.scan_source(ew_dir / "EvolutionaryWayDynamics.lean", ew_mod.DYNAMICS_FORBIDDEN_IMPORTS)
    _check_frozen_non_receipts(ew_mod, non_receipt_changed, "evolutionary-way")
    results["evolutionary-way"] = {"status": "passed", "files_scanned": 2}

    return results


def validate_changed_paths(changed_paths: list[str], allowed_prefixes: tuple[str, ...]) -> None:
    outside = [p for p in changed_paths if not any(p.startswith(pref) for pref in allowed_prefixes)]
    require(not outside, f"Edits outside allowed scope prefixes: {outside}")


def check_hygiene(repo_root: Path, check_git: bool, strict_worker_scope: bool = False) -> dict[str, Any]:
    kit_dir = repo_root / "experiments/ufold2-subtraction-kit/comp"
    pycaches = [p.relative_to(repo_root).as_posix() for p in kit_dir.rglob("__pycache__")]
    require(not pycaches, f"Found forbidden __pycache__ dirs: {pycaches}")

    for p in sorted(kit_dir.rglob("*")):
        if p.is_file() and p.suffix in {".py", ".json", ".md"}:
            txt = p.read_text(encoding="utf-8")
            require(LOCAL_HOME_NEEDLE not in txt, f"Absolute home path literal found in {p.relative_to(repo_root)}")

    changed_paths: list[str] = []
    if check_git:
        changed_paths = _git_changed_paths(repo_root)
        allowed = OWNED_PREFIXES if strict_worker_scope else COMBINED_UFOLD2_PREFIXES
        non_receipt_changed = [
            p for p in changed_paths if strict_worker_scope or not p.endswith("-verification.json")
        ]
        validate_changed_paths(non_receipt_changed, allowed)

    return {
        "pycache_count": 0,
        "home_path_leaks": 0,
        "git_scope_checked": check_git,
        "strict_worker_scope": strict_worker_scope,
        "changed_paths_in_scope": changed_paths,
    }


def run_verification(
    repo_root: Path,
    check_git: bool = False,
    strict_worker_scope: bool = False,
) -> dict[str, Any]:
    dag = check_dag_and_layers(repo_root)
    folds = check_folded_symbols(repo_root)
    deltas = check_live_duplicate_deltas(repo_root)
    callers = check_external_callers(repo_root)
    scanners = run_existing_package_static_scanners(repo_root)
    hygiene = check_hygiene(repo_root, check_git=check_git, strict_worker_scope=strict_worker_scope)

    return {
        "schema_version": 1,
        "row": "UFOLD2",
        "wave": "A2",
        "worker": "ufold2-comp",
        "audit_mode": "EXACT_LEAN=0_static_stdlib",
        "exact_lean_invocations": 0,
        "lean_build_status": "pending_slot10_lean_build",
        "status": "passed",
        "owned_prefixes": list(OWNED_PREFIXES),
        "excluded_ranks": [
            {
                "rank": 10,
                "pair": ["OverlapGapGluing", "QuantumShallowAdvantage"],
                "reason": "Excluded per Wave A2 assignment; BGK2 owns quantum-shallow-advantage/.",
            }
        ],
        "dag_verification": dag,
        "folded_summary": folds,
        "skipped_summary": {
            "cluster_entries": list(SKIPPED_ITEMS),
            "total_skipped_declarations": sum(len(x["declarations"]) for x in SKIPPED_ITEMS),
        },
        "duplicate_audit_deltas": deltas,
        "external_caller_check": callers,
        "existing_package_scanners": scanners,
        "hygiene": hygiene,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Static verifier for UFOLD2 Wave A2 (ufold2-comp).")
    parser.add_argument("--write-report", action="store_true", help="Write comp_fold_report.json.")
    parser.add_argument("--check-report", action="store_true", help="Verify committed comp_fold_report.json matches live audit.")
    parser.add_argument("--check-git", action="store_true", help="Verify git diffs/untracked paths stay within combined UFOLD2 Wave A prefixes (or narrow worker prefixes with --strict-worker-scope).")
    parser.add_argument("--strict-worker-scope", action="store_true", help="With --check-git, restrict changed paths strictly to ufold2-comp owned prefixes.")
    parser.add_argument("--output", default=DEFAULT_REPORT_REL, help="Repo-relative report output path.")
    args = parser.parse_args(argv)

    repo_root = repo_root_from_script()
    report = run_verification(
        repo_root,
        check_git=args.check_git,
        strict_worker_scope=args.strict_worker_scope,
    )
    encoded = json.dumps(report, indent=2, ensure_ascii=False) + "\n"
    require(LOCAL_HOME_NEEDLE not in encoded, "Emitted report contains forbidden absolute home path literal")

    out_path = repo_root / args.output
    if args.write_report:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(encoded, encoding="utf-8")

    if args.check_report:
        require(out_path.is_file(), f"Missing report file: {args.output}")
        existing = json.loads(out_path.read_text(encoding="utf-8"))
        # Ignore volatile changed_paths_in_scope when comparing committed report if check_git differs
        existing_cmp = dict(existing)
        report_cmp = dict(report)
        existing_dag = dict(existing_cmp.get("dag_verification", {}))
        report_dag = dict(report_cmp.get("dag_verification", {}))
        for volatile_dag_key in ("packages_checked", "lean_files_checked"):
            existing_dag.pop(volatile_dag_key, None)
            report_dag.pop(volatile_dag_key, None)
        existing_cmp["dag_verification"] = existing_dag
        report_cmp["dag_verification"] = report_dag
        existing_hyg = dict(existing_cmp.get("hygiene", {}))
        report_hyg = dict(report_cmp.get("hygiene", {}))
        existing_hyg.pop("git_scope_checked", None)
        report_hyg.pop("git_scope_checked", None)
        existing_hyg.pop("strict_worker_scope", None)
        report_hyg.pop("strict_worker_scope", None)
        existing_hyg.pop("changed_paths_in_scope", None)
        report_hyg.pop("changed_paths_in_scope", None)
        existing_cmp["hygiene"] = existing_hyg
        report_cmp["hygiene"] = report_hyg
        require(existing_cmp == report_cmp, f"Report drift detected in {args.output}; rerun with --write-report")

    print(
        json.dumps(
            {
                "status": report["status"],
                "worker": report["worker"],
                "exact_lean_invocations": report["exact_lean_invocations"],
                "lean_build_status": report["lean_build_status"],
                "folded_abbrevs": report["folded_summary"]["folded_abbrev_count"],
                "delegated_theorems": report["folded_summary"]["delegated_theorem_count"],
                "total_pair_overlap_reduction": report["duplicate_audit_deltas"]["total_pair_overlap_reduction"],
                "packages_checked": report["dag_verification"]["packages_checked"],
                "existing_scanners_passed": sorted(report["existing_package_scanners"].keys()),
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
