#!/usr/bin/env python3
"""Hardened `-B -O`-safe verifier for `OpenCarrierIdentity` (`Row OCB1`, 4 L1 `0`-axiom `Init`-only modules).

Zero bare `assert` statements; every invariant uses `require(...)`.
Enforces without modifying `lakefile.toml`, `periphery-manifest.json`, or any global hotspot:
1. Stateful lexical comment, string, & char-literal stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`, `'...'`).
2. Forbidden-token, `MARKET_WORDS`, literal home-path, strict import allowlist, and Gate 2/3a/3b/3c/4
   scanner across all 4 `OpenCarrierIdentity` modules.
3. Unmodified `.olean` compilation under `leanprover/lean4:v4.30.0-rc2` (`-DwarningAsError=true`,
   `LEAN_NUM_THREADS=1`, `BECOMING_LEAN_THREADS=1`, `BECOMING_LEAN_SLOTS=1`, `BECOMING_JOBS=1`,
   0 errors, 0 warnings), building any missing `Becoming.*` L1 prerequisites directly from repo
   sources into an isolated temporary directory (zero `Mathlib`, zero `lake` network clone).
4. Full Lean kernel `Environment` audit via `Lean.collectAxioms`, `env.getModuleIdxFor?`,
   transitive `env.header.moduleData` DFS traversal (forbidding `Mathlib`, `UniversalKernel`,
   `QuantumOperatorLayer`, `OperationalSpace`, `UmegakiDPI`, `QuantumMultiBody`,
   `ConstructiveSynthesis`, `Lean`), `Lean.isExtern`, `Lean.Compiler.getImplementedBy?`,
   `isUnsafe`, and `lambdaTelescope` unused-premise checks — requiring strictly `[]` (`0` axioms,
   zero `propext`, zero `Classical.choice`, zero `Quot.sound`) across ALL authored declarations
   (and at most `propext` on Lean-generated `injEq` compiler helpers).
5. Python `-B -O` hygiene (zero bare `assert`, zero literal home paths) and frozen/hotspot check.
6. Execution of `test_open_carrier_identity_tampers.py` under `-B -O` (`--with-tampers` / default,
   skipped only when `--skip-tampers` is given), plus `--static-only` and `--check-only` modes.

## Limitations & Failure Walls (Rule 2)
Static scans, Lean kernel compilation, and 0-axiom verification confirm formal syntactic and
kernel validity inside the `CarrierStep`, `WeightedSpan`, `CarrierBijection`, `CarrierRelSystem`,
and `RelationalTurnoverProfile` models only. They never prove empirical correspondence with
biological lineages, organismal chimeras, or deployed multi-agent systems (Rule 2), never certify
eternal persistence or canonical provenance from finite prefixes or matched aggregate counts
(`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`), and never derive normative choices from mechanistic
split-merge or widening dynamics (`独 ⊭`, `ParamIndep.cannot_entail`).
"""
from __future__ import annotations

import argparse
import ast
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
PACKAGE = "OpenCarrierIdentity"
RECEIPT_FILE = HERE / "open-carrier-identity-verification.json"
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
    ("OpenCarrierIdentity.SplitMergeLineage", "OpenCarrierIdentity/SplitMergeLineage.lean"),
    ("OpenCarrierIdentity.IdentityPhaseBoundary", "OpenCarrierIdentity/IdentityPhaseBoundary.lean"),
    ("OpenCarrierIdentity.OpenCarrierWidening", "OpenCarrierIdentity/OpenCarrierWidening.lean"),
    ("OpenCarrierIdentity.MixedTradeoffScale", "OpenCarrierIdentity/MixedTradeoffScale.lean"),
    ("OpenCarrierIdentity", "OpenCarrierIdentity.lean"),
)

ALLOWED_IMPORTS: dict[str, frozenset[str]] = {
    "OpenCarrierIdentity.SplitMergeLineage": frozenset({
        "Becoming.CoreHelpers",
        "Becoming.Kernel.Modal",
    }),
    "OpenCarrierIdentity.IdentityPhaseBoundary": frozenset({
        "Becoming.CoreHelpers",
        "Becoming.Kernel.Modal",
        "Becoming.Kernel.DissipativeOpen",
        "Becoming.ContinuedClasses",
        "Becoming.Persistence",
        "OpenCarrierIdentity.SplitMergeLineage",
    }),
    "OpenCarrierIdentity.OpenCarrierWidening": frozenset({
        "Becoming.Prelude",
        "Becoming.CoreHelpers",
        "Becoming.Kernel.Modal",
        "Becoming.Viability",
        "Becoming.Growth",
        "OpenCarrierEmergence.CarrierDynamics",
        "OpenCarrierEmergence.RenewalRichness",
    }),
    "OpenCarrierIdentity.MixedTradeoffScale": frozenset({
        "Becoming.Prelude",
        "Becoming.CoreHelpers",
        "Becoming.Kernel.Modal",
        "Becoming.Kernel.Enriched",
        "Becoming.Lexical",
        "Becoming.EvaluativeIndependence",
        "Becoming.FinitePrefixFirewall",
        "OpenCarrierIdentity.OpenCarrierWidening",
    }),
    "OpenCarrierIdentity": frozenset({
        "Becoming.Kernel.Modal",
        "Becoming.FinitePrefixFirewall",
        "OpenCarrierIdentity.SplitMergeLineage",
        "OpenCarrierIdentity.IdentityPhaseBoundary",
        "OpenCarrierIdentity.OpenCarrierWidening",
        "OpenCarrierIdentity.MixedTradeoffScale",
    }),
}

EXPECTED_THEOREMS: dict[str, frozenset[str]] = {
    "OpenCarrierIdentity.SplitMergeLineage": frozenset({
        "OpenCarrierIdentity.spanComp_assoc",
        "OpenCarrierIdentity.spanComp_id_left",
        "OpenCarrierIdentity.spanComp_id_right",
        "OpenCarrierIdentity.LineageChain.collapse_append",
        "OpenCarrierIdentity.LineageChain.collapse_reverse",
        "OpenCarrierIdentity.collapse_link_iff_nonempty_trace",
        "OpenCarrierIdentity.modal_closed_iff_self_inherits",
        "OpenCarrierIdentity.heterogeneous_no_fixed_bijection",
    }),
    "OpenCarrierIdentity.IdentityPhaseBoundary": frozenset({
        "OpenCarrierIdentity.sum_swap_orderedScale",
        "OpenCarrierIdentity.weighted_span_reserve_conserved",
        "OpenCarrierIdentity.weighted_span_reserve_le",
        "OpenCarrierIdentity.weighted_chain_reserve_conserved",
        "OpenCarrierIdentity.unique_backward_section_iff_no_merge",
        "OpenCarrierIdentity.splitTree_chain_preserves_unique_ancestor",
        "OpenCarrierIdentity.merge_ambiguity_breaks_unique_ancestor",
        "OpenCarrierIdentity.heterogeneous_coset_law",
        "OpenCarrierIdentity.conservation_span_fixed_iff",
        "OpenCarrierIdentity.world_fixed_iff_from_conservation_span",
        "OpenCarrierIdentity.bijection_span_admits_sections",
        "OpenCarrierIdentity.splitTree_backward_section_automatically_canonical",
        "OpenCarrierIdentity.symmetric_split_merge_dissolves_unique_provenance",
        "OpenCarrierIdentity.merge_bottleneck_dissolves_injective_tracking",
        "OpenCarrierIdentity.identity_phase_boundary_witness_holds",
    }),
    "OpenCarrierIdentity.OpenCarrierWidening": frozenset({
        "OpenCarrierIdentity.relAdmitsEmbed_refl",
        "OpenCarrierIdentity.relAdmitsEmbed_trans",
        "OpenCarrierIdentity.relWidens_comp_right",
        "OpenCarrierIdentity.relWidens_comp_left",
        "OpenCarrierIdentity.closed_preserved_under_pullback_widening",
        "OpenCarrierIdentity.viability_certificate_pullback",
        "OpenCarrierIdentity.webIncludes_induces_faithfulRelEmbed",
        "OpenCarrierIdentity.faithfulCapacityEmbedding_mono",
        "OpenCarrierIdentity.strictRelationalCapacityWidens_of_unmapped_renewing",
        "OpenCarrierIdentity.ProfileIso.invariants_eq",
        "OpenCarrierIdentity.heterogeneous_turnover_separates_widening_from_subset_inclusion",
    }),
    "OpenCarrierIdentity.MixedTradeoffScale": frozenset({
        "OpenCarrierIdentity.threeAxisLe_refl",
        "OpenCarrierIdentity.threeAxisLe_trans",
        "OpenCarrierIdentity.threeAxisStrict_irrefl",
        "OpenCarrierIdentity.threeAxisStrict_trans",
        "OpenCarrierIdentity.threeAxis_j1_anchor",
        "OpenCarrierIdentity.threeAxis_j1_no_trade",
        "OpenCarrierIdentity.threeAxis_lexical_basicPriority_bridge",
        "OpenCarrierIdentity.mixed_parts_incomparable_without_explicit_premise",
        "OpenCarrierIdentity.anti_scalarity_refutes_total_flattening",
        "OpenCarrierIdentity.anti_scalarity_wall_holds",
        "OpenCarrierIdentity.every_positive_tradeoff_le_iff_axis_dominated",
        "OpenCarrierIdentity.every_positive_tradeoff_strict_iff_pareto",
        "OpenCarrierIdentity.declared_premise_compares_iff",
        "OpenCarrierIdentity.tradeoffBetter_separated_from_subset_inclusion",
        "OpenCarrierIdentity.mixed_tradeoff_model_world_boundary",
        "OpenCarrierIdentity.mixed_tradeoff_evaluative_not_entails",
        "OpenCarrierIdentity.mixed_tradeoff_evaluative_boundary",
        "OpenCarrierIdentity.mixed_tradeoff_scale_master_holds",
    }),
    "OpenCarrierIdentity": frozenset({
        "OpenCarrierIdentity.bijection_welds_profile_iso_and_provenance",
        "OpenCarrierIdentity.weighted_splitTree_conserves_reserve_and_unique_ancestor",
        "OpenCarrierIdentity.span_pullback_preserves_modal_closed",
        "OpenCarrierIdentity.open_carrier_model_world_finite_prefix_boundary",
        "OpenCarrierIdentity.open_carrier_mechanics_param_indep",
        "OpenCarrierIdentity.open_carrier_evaluative_not_entails",
        "OpenCarrierIdentity.open_carrier_evaluative_param_indep_boundary",
        "OpenCarrierIdentity.open_carrier_identity_master_synthesis",
        "OpenCarrierIdentity.open_carrier_tradeoff_master_synthesis",
    }),
}

FROZEN_OR_HOTSPOT_PATHS = (
    "experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml",
    "experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json",
    "experiments/integrated-correction/general-framework/generative-basis/lean/lean-architecture.json",
    "_process/FOUNDATION-FREEZE-v1.json",
    "papers/CATALOG.json",
    "papers/README.md",
    "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/",
)

L1_SEARCH_DIRS: tuple[Path, ...] = (
    LEAN_ROOT,
    LEAN_ROOT / "becoming",
    LEAN_ROOT / "open-carrier-emergence",
    LEAN_ROOT / "deeper",
    LEAN_ROOT / "inquiry-root" / "sufficiency",
    LEAN_ROOT / "inquiry-root",
    LEAN_ROOT / "conditional",
)

SCOPE = (
    "Formal Theory (`理 ⊢`) strictly 0-axiom (`[]`) Init-only L1 Lean 4 package for Rows `OCB1` + `OCB2` "
    "(`OpenCarrierIdentity`: SplitMergeLineage, IdentityPhaseBoundary, OpenCarrierWidening, "
    "MixedTradeoffScale, and root barrel OpenCarrierIdentity.lean), closing the open formal parts of "
    "`08-METHOD.md` Items 5 and 8. Formalizes arbitrary type-changing relational spans `CarrierStep C₁ C₂`, "
    "multi-step `LineageChain` / `LineageTrace`, birth/death/split/merge/chimeric recombination spans, "
    "exact `OrderedScale` reserve conservation (`weighted_span_reserve_conserved`, "
    "`weighted_chain_reserve_conserved`), split-tree unique-ancestor preservation vs. merge ambiguity "
    "(`unique_backward_section_iff_no_merge`), heterogeneous orbit coherence recovering "
    "`Becoming.World.fixed_iff` (`world_fixed_iff_from_conservation_span`), the sharp Identity "
    "Dissolution Wall (`symmetric_split_merge_dissolves_unique_provenance`, "
    "`identity_phase_boundary_witness_holds`), carrier-independent relational embeddings & `Modal.Closed` "
    "/ `Viability.Certificate` pullback (`closed_preserved_under_pullback_widening`, "
    "`viability_certificate_pullback`), subtraction-free `RelationalTurnoverProfile` capacity widening "
    "(`faithfulCapacityEmbedding_mono`, `ProfileIso.invariants_eq`), the Mixed-Turnover "
    "Incomparability Wall (`heterogeneous_turnover_separates_widening_from_subset_inclusion`), "
    "the 3-axis non-scalar mixed-part tradeoff scale (`ThreeAxisLe`, `ThreeAxisStrict`), sharp mixed-part "
    "incomparability (`mixed_parts_incomparable_without_explicit_premise`), the `total_refutes_crossed_relations` "
    "anti-scalarity wall (`anti_scalarity_wall_holds`), explicit-premise iff & subset separation "
    "(`every_positive_tradeoff_strict_iff_pareto`, `tradeoffBetter_separated_from_subset_inclusion`), "
    "`验 ⊭` finite-prefix boundaries (`open_carrier_model_world_finite_prefix_boundary`, "
    "`mixed_tradeoff_model_world_boundary`), and `独 ⊭` evaluative boundaries "
    "(`open_carrier_evaluative_param_indep_boundary`, `mixed_tradeoff_evaluative_boundary`). Disjoint from "
    "`WG1` (`OpenCarrierEmergence`), `RB1`, `PV1`, `CS1`, `OC1`, `ISW1`, `IT12`, `KD1`, and `CFP9b`. "
    "Limitations & failure walls (Rule 2): empirical correspondence with biological lineages or "
    "engineered systems is outside the proof; finite prefixes or matched aggregate counts never "
    "certify eternal persistence (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`); dynamics never entail "
    "normative orientation or tradeoff weights (`独 ⊭`)."
)

CHAR_LITERAL = re.compile(r"(?<![\w'])'(?:[^'\\\n]|\\(?:x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|[^\n]))'")
MARKET_WORD_RE = re.compile(r"\b(?:" + "|".join(MARKET_WORDS) + r")\b", re.I)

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
    # Gate 3c: forbid any declaration whose identifier contains `firewall` (case-insensitive).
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
    # Gate 2: reject `_h...` / `_[A-Za-z]...` binders on theorem signatures.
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

    root_text = (HERE / "OpenCarrierIdentity.lean").read_text(encoding="utf-8")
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
    lake_lib = LEAN_ROOT / ".lake" / "build" / "lib" / "lean"
    extra_search = [lake_lib] if lake_lib.is_dir() else []

    direct_l1_roots = sorted({
        imp
        for imps in ALLOWED_IMPORTS.values()
        for imp in imps
        if not imp.startswith(PACKAGE)
    })
    l1_deps = _topological_l1_deps(direct_l1_roots)

    with tempfile.TemporaryDirectory(prefix="_ocb1_olean_", dir=str(HERE)) as td:
        tmp_dir = Path(td)
        lean_paths = [tmp_dir] + extra_search

        for dep_mod, dep_src in l1_deps:
            rel_olean = dep_mod.replace(".", "/") + ".olean"
            if lake_lib.is_dir() and (lake_lib / rel_olean).is_file():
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
        audit_driver = tmp_dir / "OCB1EnvAudit.lean"
        audit_driver.write_text(
            f"""import Lean.Elab.Command
import Lean.Elab.Term
import Lean.Meta.Basic
import Lean.Util.CollectAxioms
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import OpenCarrierIdentity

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
                "file": f"open-carrier-identity/{rel}",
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
                require(
                    not axs,
                    f"Disallowed axioms {axs} on authored {kind} {name} in {mod_name} (expected [])",
                )
                if kind == "theorem":
                    info["authored_theorems"][name] = axs
                else:
                    info["authored_defs"][name] = axs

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
    tamper_script = HERE / "test_open_carrier_identity_tampers.py"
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
        [sys.executable, "-B", "-O", "-m", "unittest", tamper_script.stem, "-v"],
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
        lean_files.append((f"open-carrier-identity/{rel_src}", src_path.read_text(encoding="utf-8")))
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

    source_paths = {m: f"open-carrier-identity/{rel}" for m, rel in MODULES}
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
        "row": "OCB1",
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
        "receipt": "open-carrier-identity/open-carrier-identity-verification.json",
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
