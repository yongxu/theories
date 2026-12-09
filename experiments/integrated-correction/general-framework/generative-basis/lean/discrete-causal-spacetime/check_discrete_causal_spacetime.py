#!/usr/bin/env python3
"""Hardened `-B -O`-safe verifier for `DiscreteCausalSpacetime` (`PGS1a`, 3 L1 0-axiom submodules + root).

Zero bare `assert` statements; every invariant uses `require(...)`.
Audits:
1. Stateful lexical comment & string stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`, preserving newlines).
2. Forbidden-token & multi-line import scanner for L1 `0`-axiom `Init`-only modules:
   forbids `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`,
   `skipKernelTC`, `opaque`, `partial`, `lemma`, `private`, `class`, `instance`, `#eval`, `#reduce`,
   `#exit`, `funext`, `by_cases`, `Classical.*`, duplicate `FiberSplit`/`ParamIndep`/`FinitePrefix*`
   definitions (`NSUB1`), and `Mathlib` / `UniversalKernel` / `QuantumOperatorLayer` /
   `OverlapGapGluing` / retired `CausalMetricEquivalence` / `CausalContinuumPreGeometry` /
   `DiscreteLorentzianSplitting` / `LorentzianContinuumEmergence` / `GravityAttractionBridge` /
   `Std` / `Lean` imports.
3. Single-process (`LEAN_NUM_THREADS=1`, `BECOMING_LEAN_THREADS=1`, `BECOMING_LEAN_SLOTS=1`,
   `BECOMING_JOBS=1`) compilation under `leanprover/lean4:v4.30.0-rc2` (`-DwarningAsError=true`,
   0 errors, 0 warnings) against prebuilt `Becoming` and `CFP9DiscreteGaugeGravity` `.olean`s
   without cloning `.lake` or modifying `lakefile.toml`.
4. Full Lean kernel `Environment` audit via `Lean.collectAxioms`, `env.getModuleIdxFor?`,
   transitive `env.header.moduleData` DFS traversal, `Lean.isExtern`,
   `Lean.Compiler.getImplementedBy?`, `isUnsafe`, and non-source-ranged compiler-helper checks
   (`allowed_authored = []`, `allowed_compiler = {"propext"}`).
5. Anti-drift Gate 2/3a/3b/3c/4 compliance, Python `-B -O` hygiene (no bare `assert`, no literal
   home paths), `--with-tampers` (default on unless `--skip-tampers`), `--static-only`
   (`EXACT_LEAN=0`), and `--check-only` without overwriting `utc`.

Limitations & Failure Walls (Rule 2): formal static scans and kernel-axiom checks verify formal
L1/kernel compliance only and never establish empirical correspondence to physical Lorentzian
spacetime, continuum smooth 4D manifold or Gromov-Hausdorff / Sormani-Vega convergence in `R`,
Einstein field equations, timelike Ricci curvature bounds, or elliptic `p`-d'Alembertian PDE
rigidity (`CFP13B`); finite causal-poset or line-only prefixes never certify eternal flatness or
global splitting (`验 ⊭`, `FinitePrefixFirewall`); and discrete causal-spacetime dynamics never
entails `Becoming.Unrestricted`, privileged coordinate labelings, or normative choice (`独 ⊭`,
`ParamIndep`).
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
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
REPO_ROOT = LEAN_ROOT.parents[4]
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
HOME_PATH_NEEDLE = "/" + "Users" + "/"
RECEIPT_REL = "discrete-causal-spacetime/discrete-causal-spacetime-verification.json"

L1_FORBIDDEN_TOKENS = (
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bunsafe\b",
    r"@\[[^\]]*\bimplemented_by\b",
    r"@\[[^\]]*\bextern\b",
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
)
CORE_FORBIDDEN_IMPORTS = (
    "Mathlib",
    "QuantumOperatorLayer",
    "UniversalKernel",
    "OverlapGapGluing",
    "CausalMetricEquivalence",
    "CausalContinuumPreGeometry",
    "DiscreteLorentzianSplitting",
    "LorentzianContinuumEmergence",
    "GravityAttractionBridge",
    "Std",
    "Lean",
)

DUP_DECL_PATTERNS = {
    "FiberSplit": re.compile(
        r"^\s*(?:public\s+|protected\s+)?(?:structure|def|abbrev|inductive)\s+FiberSplit\b",
        re.MULTILINE,
    ),
    "ParamIndep": re.compile(
        r"^\s*(?:public\s+|protected\s+)?(?:def|abbrev|structure)\s+ParamIndep\b",
        re.MULTILINE,
    ),
    "FinitePrefix": re.compile(
        r"^\s*(?:public\s+|protected\s+)?(?:def|abbrev|structure)\s+FinitePrefix(?!Agree\b)\w*\b",
        re.MULTILINE,
    ),
}

SCOPE = (
    "Formal Theory (`理 ⊢`) Lean 4 verification of unified `DiscreteCausalSpacetime` (`PGS1a`, "
    "absorbing `CFP10A` + `CFP11A` + `CFP13A` + `PF3` KR-suppression/`P_2D_6`) across four zero-axiom Init-only L1 submodules "
    "(`CausalOrderAndProperTime`, `ContinuumPreGeometry`, `BusemannSplittingAndRadar`, `CausalSetSuppressionAndFiberSplit`, `NonAbelianEdgeAndPhaseCancellation`) plus root "
    "synthesis module (`DiscreteCausalSpacetime.lean`). Formalizes finite `CausalChain`s and "
    "computable Lorentzian `properTime` with `properTime_reverse_triangle`, `CausalIso` invariance, "
    "Malament order-alone blindness vs. Alexandrov conformal volume separation, carrier-blind WEP vs. "
    "species-coupled countermodel, single-worldline flatness vs. paired-geodesic tidal deviation, "
    "spacelike no-signaling, Myrheim-Meyer 1D/2D/3D causal dimension separation, and `Viability.Kernel` "
    "/ `OpenFuture` persistence (`CausalOrderAndProperTime`); constructive 3-layer Kleitman-Rothschild "
    "`krPoset` height-3 bottleneck and quadratic link breach (`kr_vs_manifold_action_gap`, "
    "`kr_excluded_from_area_law_viability_kernel`), `DiscreteLorentzianSpace` lifted directly from "
    "`CausalPoset` via `properTime`, Bellman-Ford Sormani-Vega `nullDist` metric laws, "
    "`CausalRGMorphism` reverse-triangle & `Gfp` preservation, size-only KR obstruction, and discrete "
    "Alexandrov volume sandwiches (`ContinuumPreGeometry`); unified `0`-axiom `Int` kernel, "
    "`SignedCausalSpace` bridged from both `CausalPoset` and `DiscreteLorentzianSpace`, Busemann "
    "monotonicity, sandwich, vanishing gap, `1`-steepness, and zero-gap co-ray gluing, causal radar "
    "metric axioms, 2D Minkowski isometric splitting, curved-cone countermodel, and `Viability.Kernel` "
    "/ `SeqGrowth` persistence (`BusemannSplittingAndRadar`); plus unified root `DiscreteCausalSpacetimeLaw`, "
    "Boundary 1 (`验 ⊭`, `FinitePrefixFirewall`), and Boundary 2 (`独 ⊭`, `ParamIndep`). "
    "Not proved & failure walls (Rule 2): theorems hold strictly inside discrete `Init`-only models "
    "and never establish empirical correspondence to physical Lorentzian spacetime, smooth 4D manifold "
    "or Gromov-Hausdorff / Sormani-Vega continuum convergence in `R`, Einstein field equations, "
    "timelike Ricci curvature bounds, or elliptic `p`-d'Alembertian PDE rigidity (`CFP13B`); finite "
    "causal-poset or line-only prefixes never certify eternal flatness or global splitting (`验 ⊭`); "
    "and discrete causal-spacetime dynamics never entails `Becoming.Unrestricted` or normative choice (`独 ⊭`)."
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
        "mod": "DiscreteCausalSpacetime.CausalOrderAndProperTime",
        "rel": "discrete-causal-spacetime/DiscreteCausalSpacetime/CausalOrderAndProperTime.lean",
        "layer": "L1",
        "expected": frozenset({
            "DiscreteCausalSpacetime.properTime_reverse_triangle",
            "DiscreteCausalSpacetime.causalIso_preserves_properTime",
            "DiscreteCausalSpacetime.causalIso_preserves_links",
            "DiscreteCausalSpacetime.order_alone_misses_conformal_volume",
            "DiscreteCausalSpacetime.order_plus_volume_separates_conformal_fibers",
            "DiscreteCausalSpacetime.weak_equivalence_principle_from_carrier_blindness",
            "DiscreteCausalSpacetime.species_coupled_force_breaks_wep",
            "DiscreteCausalSpacetime.local_flatness_vs_global_tidal_deviation",
            "DiscreteCausalSpacetime.spacelike_no_causal_path",
            "DiscreteCausalSpacetime.spacelike_cannot_influence",
            "DiscreteCausalSpacetime.dimension_split_1d_2d_3d",
            "DiscreteCausalSpacetime.geodesic_persists_in_viability_kernel",
            "DiscreteCausalSpacetime.seqGrowth_open_future_unbounded",
        }),
    },
    {
        "mod": "DiscreteCausalSpacetime.ContinuumPreGeometry",
        "rel": "discrete-causal-spacetime/DiscreteCausalSpacetime/ContinuumPreGeometry.lean",
        "layer": "L1",
        "expected": frozenset({
            "DiscreteCausalSpacetime.krPoset_height_le_three",
            "DiscreteCausalSpacetime.krPoset_link_count_quadratic",
            "DiscreteCausalSpacetime.krPoset_violates_area_law_cut_budget",
            "DiscreteCausalSpacetime.diamondGrid2D_link_count_le",
            "DiscreteCausalSpacetime.kr_vs_manifold_action_gap",
            "DiscreteCausalSpacetime.kr_excluded_from_area_law_viability_kernel",
            "DiscreteCausalSpacetime.nullDist_self",
            "DiscreteCausalSpacetime.nullDist_symm",
            "DiscreteCausalSpacetime.nullDist_triangle",
            "DiscreteCausalSpacetime.nullDist_causal_eq_time_diff",
            "DiscreteCausalSpacetime.causal_rg_induced_reverse_triangle",
            "DiscreteCausalSpacetime.causal_rg_preserves_reverse_triangle",
            "DiscreteCausalSpacetime.causal_rg_preserves_gfp_viability",
            "DiscreteCausalSpacetime.coarse_graining_kr_height_obstruction",
            "DiscreteCausalSpacetime.alexandrov_doubling_volume_sandwich",
            "DiscreteCausalSpacetime.rg_alexandrov_volume_sandwich",
        }),
    },
    {
        "mod": "DiscreteCausalSpacetime.BusemannSplittingAndRadar",
        "rel": "discrete-causal-spacetime/DiscreteCausalSpacetime/BusemannSplittingAndRadar.lean",
        "layer": "L1",
        "expected": frozenset({
            "DiscreteCausalSpacetime.bPlusApprox_antitone",
            "DiscreteCausalSpacetime.bMinusApprox_monotone",
            "DiscreteCausalSpacetime.bMinusApprox_le_bPlusApprox",
            "DiscreteCausalSpacetime.busemann_gap_vanishes_on_line",
            "DiscreteCausalSpacetime.busemann_steep_time_function",
            "DiscreteCausalSpacetime.zero_gap_glues_complete_line",
            "DiscreteCausalSpacetime.radarDist_self",
            "DiscreteCausalSpacetime.radarDist_triangle",
            "DiscreteCausalSpacetime.radarDist_symm_of_time_reversal",
            "DiscreteCausalSpacetime.minkowskiGrid2D_splits_isometrically",
            "DiscreteCausalSpacetime.curved_cone_gap_strictly_positive",
            "DiscreteCausalSpacetime.parallel_lines_persist_in_viability_kernel",
            "DiscreteCausalSpacetime.parallel_zero_gap_fiber_gfp",
            "DiscreteCausalSpacetime.parallel_lines_seqGrowth_gfp",
            "DiscreteCausalSpacetime.discreteLorentzian_busemann_steep",
            "DiscreteCausalSpacetime.causalPoset_busemann_steep_from_properTime",
        }),
    },
    {
        "mod": "DiscreteCausalSpacetime.CausalSetSuppressionAndFiberSplit",
        "rel": "discrete-causal-spacetime/DiscreteCausalSpacetime/CausalSetSuppressionAndFiberSplit.lean",
        "layer": "L1",
        "expected": frozenset({
            "DiscreteCausalSpacetime.sparseBipartitePoset_height_le_two",
            "DiscreteCausalSpacetime.sparseBipartitePoset_interval_pos_zero",
            "DiscreteCausalSpacetime.sparseBipartitePoset_linkCount",
            "DiscreteCausalSpacetime.linearChainPoset_linkCount",
            "DiscreteCausalSpacetime.linearChainPoset_interval1_and_three_chain",
            "DiscreteCausalSpacetime.p2d6_link_budget_fiber_split",
            "DiscreteCausalSpacetime.p2d6_link_budget_cannot_certify",
            "DiscreteCausalSpacetime.p2d6_interval_widening_resolves",
            "DiscreteCausalSpacetime.loomis_carlip_kr_suppression_threshold",
            "DiscreteCausalSpacetime.loomis_carlip_kr_suppression_at_two",
            "DiscreteCausalSpacetime.loomis_carlip_kr_vs_manifold_boltzmann_gap",
            "DiscreteCausalSpacetime.linearChainPoset_no_spacelike",
            "DiscreteCausalSpacetime.diamondGrid2D_hasSpacelikePair",
            "DiscreteCausalSpacetime.kr_suppression_insufficient_for_higher_dim",
            "DiscreteCausalSpacetime.causal_suppression_prefix_never_certifies",
            "DiscreteCausalSpacetime.causal_suppression_not_entails_normative",
        }),
    },
    {
        "mod": "DiscreteCausalSpacetime.NonAbelianEdgeAndPhaseCancellation",
        "rel": "discrete-causal-spacetime/DiscreteCausalSpacetime/NonAbelianEdgeAndPhaseCancellation.lean",
        "layer": "L1",
        "expected": frozenset({
            "DiscreteCausalSpacetime.nonabelian_edge_center_fiber_split",
            "DiscreteCausalSpacetime.abelian_edge_gaps_vanish",
            "DiscreteCausalSpacetime.dyadic_hilbert_dim_lower_bound",
            "DiscreteCausalSpacetime.nonabelian_casimir_gap_pos",
            "DiscreteCausalSpacetime.nonAbelianGaugeSectors_exact_gap",
            "DiscreteCausalSpacetime.oscKRBlock_cancels",
            "DiscreteCausalSpacetime.manifoldPhaseList_pos",
            "DiscreteCausalSpacetime.osc_kr_cancellation_manifold_survives",
            "DiscreteCausalSpacetime.cancellingPhaseSeq_partial_sum_cancels",
            "DiscreteCausalSpacetime.runawayPhaseSeq_partial_sum_unbounded",
            "DiscreteCausalSpacetime.lorentzian_phase_prefix_cannot_certify",
            "DiscreteCausalSpacetime.lorentzian_phase_cancel_not_entails_normative",
            "DiscreteCausalSpacetime.nonabelian_edge_not_entails_target",
        }),
    },
    {
        "mod": "DiscreteCausalSpacetime",
        "rel": "discrete-causal-spacetime/DiscreteCausalSpacetime.lean",
        "layer": "L1",
        "expected": frozenset({
            "DiscreteCausalSpacetime.discreteCausalSpacetimeLaw_holds",
            "DiscreteCausalSpacetime.discreteCausalSpacetime_suppression_law_holds",
            "DiscreteCausalSpacetime.discreteCausalSpacetime_edge_phase_law_holds",
            "DiscreteCausalSpacetime.discrete_causal_spacetime_prefix_never_certifies",
            "DiscreteCausalSpacetime.discrete_causal_spacetime_not_entails_normative",
            "DiscreteCausalSpacetime.discrete_causal_spacetime_unrestricted_countermodel",
        }),
    },
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_comments_lexical(src: str) -> str:
    """State-machine comment & string stripper preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_string = False
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        else:
            if ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            elif ch == "/" and nxt == "-":
                block_depth = 1
                i += 2
            elif ch == '"':
                in_string = True
                i += 1
            else:
                out.append(ch)
                i += 1
    require(block_depth == 0, "Unclosed block comment in Lean source")
    require(not in_string, "Unclosed string literal in Lean source")
    return "".join(out)


def scan_source(path: Path, forbidden_imports: tuple[str, ...]) -> None:
    text = path.read_text(encoding="utf-8")
    require(HOME_PATH_NEEDLE not in text, f"Absolute home path found in {path.name}")
    code = strip_comments_lexical(text)
    for pat in L1_FORBIDDEN_TOKENS:
        m = re.search(pat, code)
        require(m is None, f"Forbidden token {pat!r} ({m.group(0) if m else ''!r}) found in {path.name}")
    for m in re.finditer(r"\bimport\b\s+(?:all\s+)?([A-Za-z0-9_.«»]+)", code):
        mod = m.group(1)
        for bad in forbidden_imports:
            require(
                not (mod == bad or mod.startswith(bad + ".")),
                f"Forbidden import {mod!r} in {path.name}",
            )
    for prim, pat in DUP_DECL_PATTERNS.items():
        m = pat.search(code)
        require(m is None, f"Forbidden duplicate primitive redefinition {prim!r} in {path.name}")


def check_python_hygiene() -> None:
    for py_path in sorted(HERE.glob("*.py")):
        src = py_path.read_text(encoding="utf-8")
        require(HOME_PATH_NEEDLE not in src, f"Absolute home path found in {py_path.name}")
        tree = ast.parse(src, filename=str(py_path))
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        require(not asserts, f"Bare assert found in {py_path.name}")


def check_anti_drift_on_package(lean_files: list[tuple[str, str]], check_expected: bool = True) -> dict[str, int]:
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

    root_path = HERE / "DiscreteCausalSpacetime.lean"
    root_text = root_path.read_text(encoding="utf-8") if root_path.is_file() else ""
    require(len(SCOPE) >= 80, "Gate 4 SCOPE too short")
    require(
        bool(gates.LIMITATION_RE.search(SCOPE + "\n" + root_text[:4000])),
        "Gate 4 missing explicit limitations / failure walls",
    )

    if check_expected:
        thm_names = {t.full_name for t in theorems}
        for spec in MODULE_SPECS:
            missing = set(spec["expected"]) - thm_names
            require(not missing, f"Expected theorems missing from {spec['mod']}: {sorted(missing)}")

    return {
        "theorems": len(theorems),
        "declarations": len(decls),
    }


def find_lean_binary() -> str:
    env_lean = os.environ.get("LEAN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    toolchain_bin = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.30.0-rc2" / "bin" / "lean"
    if toolchain_bin.is_file():
        return str(toolchain_bin)
    elan = shutil.which("elan")
    if elan:
        res = subprocess.run([elan, "which", "lean"], capture_output=True, text=True, check=False)
        if res.returncode == 0 and res.stdout.strip():
            return res.stdout.strip()
    lean = shutil.which("lean")
    if lean:
        return lean
    raise RuntimeError("Could not locate Lean binary")


def find_becoming_olean_dir() -> Path:
    candidates: list[Path] = [LEAN_ROOT / ".lake" / "build" / "lib" / "lean"]
    res = subprocess.run(
        ["git", "-C", str(LEAN_ROOT), "rev-parse", "--git-common-dir"],
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode == 0 and res.stdout.strip():
        common = Path(res.stdout.strip())
        if not common.is_absolute():
            common = (LEAN_ROOT / common).resolve()
        repo_main = common.parent
        candidates.append(
            repo_main
            / "experiments"
            / "integrated-correction"
            / "general-framework"
            / "generative-basis"
            / "lean"
            / ".lake"
            / "build"
            / "lib"
            / "lean"
        )
    for cand in candidates:
        if (cand / "Becoming" / "Kernel" / "Modal.olean").is_file() and (cand / "Becoming" / "Significance.olean").is_file():
            return cand
    raise RuntimeError("Could not locate precompiled Becoming .olean directory")


def find_lean_stdlib_dir(lean_bin: str) -> Path | None:
    bin_path = Path(lean_bin).resolve()
    cand = bin_path.parent.parent / "lib" / "lean"
    if cand.is_dir():
        return cand
    return None


def _discover_core_sources() -> dict[str, Path]:
    src_map: dict[str, Path] = {}
    src_roots = [
        LEAN_ROOT / "becoming",
        LEAN_ROOT / "cfp9-discrete-gauge-gravity",
        LEAN_ROOT,
    ]
    for root_dir in src_roots:
        if not root_dir.is_dir():
            continue
        for p in sorted(root_dir.rglob("*.lean")):
            if ".lake" in p.parts:
                continue
            if root_dir == LEAN_ROOT and p.parent != LEAN_ROOT:
                continue
            rel = p.relative_to(root_dir)
            mod = ".".join(rel.with_suffix("").parts)
            src_map.setdefault(mod, p)
    return src_map


def prepare_becoming_deps(
    out_dir: Path,
    lean_bin: str,
    becoming_oleans: Path,
    stdlib_dir: Path | None,
) -> None:
    """Populate `out_dir` with symlinks to fresh prebuilt `Becoming` / `CFP9DiscreteGaugeGravity` `.olean`s."""
    repo_main_lean = becoming_oleans.parents[3]
    src_map = _discover_core_sources()
    own_mods = {spec["mod"] for spec in MODULE_SPECS}
    deps: dict[str, list[str]] = {}

    def parse_deps(mod: str, src_override: Path | None = None) -> None:
        if mod in deps or mod.startswith(("Init", "Std", "Lean", "Mathlib")):
            return
        src = src_override or src_map.get(mod)
        if src is None or not src.is_file():
            deps[mod] = []
            return
        txt = strip_comments_lexical(src.read_text(encoding="utf-8"))
        imps = [
            i.replace("«", "").replace("»", "")
            for i in re.findall(r"\bimport\s+(?:all\s+)?([\w.«»]+)", txt)
        ]
        deps[mod] = [i for i in imps if not i.startswith(("Init", "Std", "Lean", "Mathlib"))]
        for i in deps[mod]:
            parse_deps(i)

    for spec in MODULE_SPECS:
        src_path = LEAN_ROOT / spec["rel"]
        if src_path.is_file():
            parse_deps(spec["mod"], src_path)

    modal_ol = becoming_oleans / "Becoming" / "Kernel" / "Modal.olean"
    cutoff = (modal_ol.stat().st_mtime - 600.0) if modal_ol.is_file() else 0.0
    need: dict[str, bool] = {}
    build_order: list[tuple[str, Path]] = []

    def compute_need(mod: str) -> bool:
        if mod in need:
            return need[mod]
        child_flags = [compute_need(d) for d in deps.get(mod, [])]
        if mod in own_mods:
            need[mod] = False
            return False
        ol = becoming_oleans / (mod.replace(".", "/") + ".olean")
        stale = not ol.is_file()
        if not stale and cutoff:
            if ol.stat().st_mtime < cutoff:
                stale = True
            elif mod in src_map:
                rel_path = src_map[mod].relative_to(LEAN_ROOT)
                main_src = repo_main_lean / rel_path
                if main_src.is_file() and ol.stat().st_mtime < main_src.stat().st_mtime:
                    stale = True
        res = stale or any(child_flags)
        need[mod] = res
        if res and mod in src_map:
            build_order.append((mod, src_map[mod]))
        return res

    for spec in MODULE_SPECS:
        compute_need(spec["mod"])

    skip = {m for m, _ in build_order} | {"Becoming.PredicateIteration"}
    for ol in becoming_oleans.rglob("*.olean"):
        rel = ol.relative_to(becoming_oleans)
        mod = ".".join(rel.with_suffix("").parts)
        if mod in skip:
            continue
        target = out_dir / rel
        if not target.exists():
            target.parent.mkdir(parents=True, exist_ok=True)
            target.symlink_to(ol)

    if not build_order:
        return

    deps_cache = Path(tempfile.gettempdir()) / "pgs1a-discrete-deps-v1"
    deps_cache.mkdir(parents=True, exist_ok=True)
    path_parts = [str(out_dir)]
    if stdlib_dir is not None:
        path_parts.append(str(stdlib_dir))
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(path_parts)
    env["LEAN_NUM_THREADS"] = "1"
    env["BECOMING_LEAN_THREADS"] = "1"
    env["BECOMING_LEAN_SLOTS"] = "1"
    env["BECOMING_JOBS"] = "1"

    for mod, src in build_order:
        rel_ol = Path(mod.replace(".", "/") + ".olean")
        out_ol = out_dir / rel_ol
        out_ol.parent.mkdir(parents=True, exist_ok=True)
        cached_ol = deps_cache / rel_ol
        if cached_ol.is_file() and cached_ol.stat().st_mtime >= src.stat().st_mtime:
            if not out_ol.exists():
                out_ol.symlink_to(cached_ol)
            continue
        rel_src = Path(mod.replace(".", "/") + ".lean")
        dst_src = out_dir / rel_src
        dst_src.parent.mkdir(parents=True, exist_ok=True)
        dst_src.write_bytes(src.read_bytes())
        proc = subprocess.run(
            [lean_bin, "-o", str(rel_ol), str(rel_src)],
            cwd=str(out_dir),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        require(
            proc.returncode == 0,
            f"Prebuild dependency {mod} failed: {proc.stderr.strip() or proc.stdout.strip()}",
        )
        cached_ol.parent.mkdir(parents=True, exist_ok=True)
        cached_ol.write_bytes(out_ol.read_bytes())


def run_lean_cmd(
    lean_bin: str,
    args: list[str],
    lean_paths: list[Path],
) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    env["BECOMING_LEAN_THREADS"] = "1"
    env["BECOMING_LEAN_SLOTS"] = "1"
    env["BECOMING_JOBS"] = "1"
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in lean_paths)
    return subprocess.run(
        [lean_bin, *args],
        cwd=str(HERE),
        capture_output=True,
        text=True,
        check=False,
        env=env,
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
    lean_bin: str | None = None,
    extra_lean_paths: list[Path] | None = None,
    staging_dir: Path | None = None,
) -> dict:
    """Compile unmodified `source_path` to a temp `.olean` under dotted path and audit via Lean kernel."""
    scan_source(source_path, forbidden_imports)
    if lean_bin is None:
        lean_bin = find_lean_binary()
    stdlib_dir = find_lean_stdlib_dir(lean_bin)

    ctx = (
        contextlib.nullcontext(str(staging_dir))
        if staging_dir is not None
        else tempfile.TemporaryDirectory(prefix="_pgs1a_olean_", dir=str(HERE))
    )
    with ctx as td:
        tmp_dir = Path(td)
        if extra_lean_paths is None:
            becoming_oleans = find_becoming_olean_dir()
            deps_dir = tmp_dir / "_deps"
            deps_dir.mkdir(parents=True, exist_ok=True)
            prepare_becoming_deps(deps_dir, lean_bin, becoming_oleans, stdlib_dir)
            base_paths = [tmp_dir, deps_dir]
        else:
            base_paths = [tmp_dir, *extra_lean_paths]
        if stdlib_dir is not None and stdlib_dir not in base_paths:
            base_paths.append(stdlib_dir)

        parts = mod_name.split(".")
        olean_path = tmp_dir.joinpath(*parts).with_suffix(".olean")
        olean_path.parent.mkdir(parents=True, exist_ok=True)

        comp = run_lean_cmd(
            lean_bin,
            ["-DwarningAsError=true", "-o", str(olean_path), str(source_path)],
            lean_paths=base_paths,
        )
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
import Lean.Util.CollectAxioms
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import {mod_name}

open Lean Elab Command in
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
        proc = run_lean_cmd(lean_bin, [str(audit_driver)], lean_paths=base_paths)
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
    tamper_script = HERE / "test_discrete_causal_spacetime_tampers.py"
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
        [sys.executable, "-B", "-O", "-m", "unittest", str(tamper_script), "-v"],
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
        scan_source(src_path, CORE_FORBIDDEN_IMPORTS)
        lean_files.append((spec["rel"], src_path.read_text(encoding="utf-8")))
        sha_map[spec["mod"]] = sha256_file(src_path)
        scanned.append(spec["mod"])

    counts = check_anti_drift_on_package(lean_files, check_expected=True)
    tampers_ok = False if skip_tampers else run_tampers(force_static_only=True)
    print(json.dumps({
        "mode": "static-only",
        "phase": "phase-1-EXACT_LEAN=0",
        "status": "passed",
        "python_optimize": bool(sys.flags.optimize),
        "tampers_checked": tampers_ok,
        "scanned_modules": scanned,
        "theorem_count": counts["theorems"],
        "declaration_count": counts["declarations"],
        "source_sha256": sha_map,
    }, ensure_ascii=False, indent=2))
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--with-tampers", action="store_true", help="Run negative tamper suite (default on)")
    ap.add_argument("--skip-tampers", action="store_true")
    ap.add_argument("--check-only", action="store_true")
    ap.add_argument(
        "--static-only",
        action="store_true",
        help="Run lexical/import/anti-drift scan + non-Lean tampers without invoking Lean",
    )
    args = ap.parse_args()

    if args.static_only or os.environ.get("EXACT_LEAN") == "0":
        return run_static_only(skip_tampers=args.skip_tampers)

    check_python_hygiene()
    out_path = HERE / "discrete-causal-spacetime-verification.json"

    lean_bin = find_lean_binary()
    becoming_oleans = find_becoming_olean_dir()
    stdlib_dir = find_lean_stdlib_dir(lean_bin)

    lean_files: list[tuple[str, str]] = []
    modules_out: list[dict] = []
    source_paths: dict[str, str] = {}
    source_sha256: dict[str, str] = {}
    total_thms = 0
    total_defs = 0

    with tempfile.TemporaryDirectory(prefix="_pgs1a_olean_", dir=str(HERE)) as shared_td:
        shared_dir = Path(shared_td)
        deps_dir = shared_dir / "_deps"
        deps_dir.mkdir(parents=True, exist_ok=True)
        prepare_becoming_deps(deps_dir, lean_bin, becoming_oleans, stdlib_dir)
        extra_paths = [deps_dir] + ([stdlib_dir] if stdlib_dir is not None else [])

        for spec in MODULE_SPECS:
            mod_name = spec["mod"]
            src_path = LEAN_ROOT / spec["rel"]
            require(src_path.exists(), f"Missing {src_path}")
            scan_source(src_path, CORE_FORBIDDEN_IMPORTS)
            lean_files.append((spec["rel"], src_path.read_text(encoding="utf-8")))
            audit = compile_and_audit_module(
                src_path,
                mod_name,
                allowed_authored=frozenset(),
                allowed_compiler=frozenset({"propext"}),
                forbidden_imports=CORE_FORBIDDEN_IMPORTS,
                expected_theorems=spec["expected"],
                lean_bin=lean_bin,
                extra_lean_paths=extra_paths,
                staging_dir=shared_dir,
            )
            sha = sha256_file(src_path)
            modules_out.append({
                "module": mod_name,
                "file": spec["rel"],
                "sha256": sha,
                "layer": spec["layer"],
                "layer_role": "L1-zero-axiom-core",
                "axiom_policy": "zero-axiom-authored (Init-only; zero transitive Mathlib)",
                **audit,
            })
            source_paths[mod_name] = spec["rel"]
            source_sha256[mod_name] = sha
            total_thms += audit["authored_theorem_count"]
            total_defs += audit["authored_def_and_type_count"]

    check_anti_drift_on_package(lean_files, check_expected=True)
    tampers_ok = False if args.skip_tampers else run_tampers(force_static_only=False)

    if args.check_only:
        require(out_path.exists(), f"--check-only requires existing receipt {out_path}")
        committed = json.loads(out_path.read_text(encoding="utf-8"))
        require(committed.get("status") == "passed", "Committed receipt status != passed")
        require(committed.get("tampers_checked") is True, "Committed receipt tampers_checked != True")
        require(committed.get("scope") == SCOPE, "Committed receipt scope differs from checker SCOPE")
        require(committed.get("modules") == modules_out, "Committed receipt modules differ from live kernel audit")
        require(HOME_PATH_NEEDLE not in json.dumps(committed), "Absolute home path found in committed receipt")
        print(json.dumps({
            "mode": "check-only",
            "status": "passed",
            "python_optimize": bool(sys.flags.optimize),
            "tampers_checked": tampers_ok,
            "total_authored_theorems": total_thms,
            "receipt_preserved": True,
        }, ensure_ascii=False, indent=2))
        return 0

    receipt = {
        "schema_version": 3,
        "package": "DiscreteCausalSpacetime",
        "bridge_module": "DiscreteCausalSpacetime",
        "row": "PGS1a",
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
    }
    receipt_text = json.dumps(receipt, ensure_ascii=False, indent=2) + "\n"
    require(HOME_PATH_NEEDLE not in receipt_text, "Absolute home path found in generated receipt")
    out_path.write_text(receipt_text, encoding="utf-8")
    print(json.dumps({
        "mode": "write-receipt",
        "status": receipt["status"],
        "python_optimize": receipt["python_optimize"],
        "tampers_checked": receipt["tampers_checked"],
        "total_authored_theorems": total_thms,
        "total_authored_declarations": receipt["total_authored_declarations"],
        "receipt_rel": RECEIPT_REL,
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
