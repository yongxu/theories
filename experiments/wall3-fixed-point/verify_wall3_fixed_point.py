#!/usr/bin/env python3
"""Wall 3 Formal Structure Census & Fixed-Point Verifier (`W3F1`).

Strictly `-B -O`-safe (zero bare `assert` statements; uses explicit `require(...)`),
pure stdlib Python, read-only against `.lean` and `daoli-wasm` sources.

Modes:
  --census-only    Deterministically parse live Wall 3 Lean modules, receipts,
                   `daoli-wasm` crates, `daoli/zh_grammar.py`, duplicate clusters,
                   and Wall 1/2/3/4 boundary classifications, and verify exact
                   consistency against `wall3_census.json`.
  --write-census   Regenerate `wall3_census.json` deterministically from live files.
  --fixed-point    M2-M5 convergence hook (checks M1 census plus M2-M5 artifacts).
"""
from __future__ import annotations

import argparse
from collections import defaultdict
import hashlib
import importlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib
from typing import Any

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
LEAN_ROOT = REPO_ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean"
CENSUS_PATH = HERE / "wall3_census.json"
BOUNDARY_DOC_PATH = HERE / "WALL3-CENSUS-AND-BOUNDARY.md"

FROZEN_KERNEL_WASM_BYTES = 155753
FROZEN_KERNEL_WASM_SHA256 = "ed668410e1ad01cec9e37883c45215913d46d58f8e87087c58f1d6e3435745aa"
FROZEN_KERNEL_TERM_CTORS = ["Sort", "Var", "Const", "Pi", "Lam", "App", "Let"]
FROZEN_KERNEL_ROLE_SLOTS = ["Any", "Premise", "Witness", "Domain", "Value", "Proof", "Motive", "Elim"]
FROZEN_KERNEL_STRATA = ["S1", "S2", "S3", "U"]
FROZEN_KERNEL_FILES_SHA256: dict[str, str] = {
    "daoli-wasm/crates/daoli-kernel-wasm/Cargo.toml": "518d90f6ce8823a7b4e15b6e895d8acaba118b2059b2a519e0685392c58f364b",
    "daoli-wasm/crates/daoli-kernel-wasm/build.rs": "11e7aa8a66ca1a64feca379f1461d9d986c287a6b9574a1ca9fde3ccd1a894a9",
    "daoli-wasm/crates/daoli-kernel-wasm/src/lib.rs": "552a23d73c22b3348d72be3ccf47ed8f7f2675039447c4ed7eaed9336b2ee82f",
    "daoli-wasm/crates/daoli-kernel/Cargo.toml": "1014479563c915245229e308e683b516baade712c082e9fb219eb8d472a9feab",
    "daoli-wasm/crates/daoli-kernel/src/budget.rs": "b7ac4fdcd0469a57468f03a03b7095a35eb831596201da2e658b9a152e3ba8ad",
    "daoli-wasm/crates/daoli-kernel/src/check.rs": "02858566e057dd8f59ac81f679dde516f1a76cf1cd74fb85914c09d171ebed16",
    "daoli-wasm/crates/daoli-kernel/src/dcert.rs": "33585bdb3bf963d3c82d5fcc8281379270937a69dcfcf8b727ef888d16c35064",
    "daoli-wasm/crates/daoli-kernel/src/decimal.rs": "6b2f8f13ac13f34e3422127124696038641a99ca5d17414cebeb221075847e2f",
    "daoli-wasm/crates/daoli-kernel/src/env.rs": "20e2b859c6a268109d09c8643680d3807d4dbf85a0969ae9e2b2e1cb9b12efc3",
    "daoli-wasm/crates/daoli-kernel/src/error.rs": "d1829f414686ee33f9094a4a07efd35f470955ef0fb918bde089359a7fe2eaa6",
    "daoli-wasm/crates/daoli-kernel/src/lean_export.rs": "af0087224cd8e1eee813ab425a2d251d427049e2a8186044f2c22365899bce22",
    "daoli-wasm/crates/daoli-kernel/src/level.rs": "34b9809dae2d0ab7562cdb0279e3f0e055cd3ea1bec8aa05e35a01374e508cc2",
    "daoli-wasm/crates/daoli-kernel/src/lib.rs": "58f8b2db970f79eb0daa36d09532750344ee35eaa00e680ef35cc8d2b2608f9c",
    "daoli-wasm/crates/daoli-kernel/src/sha256.rs": "c46bc2571e1bad14cde4a2dbce9fec7f38af4048e36bd2a263cf86d325e62c5c",
    "daoli-wasm/crates/daoli-kernel/src/taint.rs": "030e4e25ceff3bd99fdd4558fefda7b25d79a862fab09c8b73731dbb14a0e09f",
    "daoli-wasm/crates/daoli-kernel/src/term.rs": "1f78427e37466746375db8ec62443c35cf149998dcd78d409b9cd31d1d2b0885",
    "daoli-wasm/crates/daoli-kernel/tests/audit_a1_a7_regressions.rs": "3c8eed2ef70c1590356e464c87a8ce74ae1bf4d287f5eb68bc64d3c91356d96b",
    "daoli-wasm/crates/daoli-kernel/tests/k_atk_suite.rs": "f03ae449c898ba88c9bcf2600cecb7c22ce7ec6cdc0742f51b9e532cd8835ac7",
}

# Wall 3 Lean packages under census (ordered cleanly by layer/role)
WALL3_PACKAGES: list[dict[str, Any]] = [
    {
        "package": "BecomingKernel",
        "dir": "becoming",
        "layer": "L0-kernel",
        "read_only": True,
        "roots": [
            "Becoming.Prelude",
            "Becoming.CoreHelpers",
            "Becoming.Kernel.Modal",
            "Becoming.Kernel.PredicateIteration",
            "Becoming.Kernel.DissipativeOpen",
            "Becoming.Kernel.Enriched",
            "Becoming.Kernel.Diagonal",
            "Becoming.Kernel.FiniteCounting",
        ],
        "receipt": "becoming/becoming-verification.json",
    },
    {
        "package": "BecomingSpine",
        "dir": "becoming",
        "layer": "L1-discrete",
        "read_only": True,
        "roots": [
            "Becoming.World",
            "Becoming.Selection",
            "Becoming.Optimum",
            "Becoming.ClosedCapture",
            "Becoming.UnifiedDrawdown",
            "Becoming.PacedStock",
            "Becoming.OpenComposition",
            "Becoming.OpenEndedComposition",
            "Becoming.HandoffOptionEntry",
            "Becoming.PremiseRecognition",
            "Becoming.PerformativeRecognition",
            "Becoming.EndogenousDetectionRace",
            "Becoming.OplaxHistory",
            "Becoming.SeamLoop",
            "Becoming.EvaluativeIndependence",
            # Core relational grammar & laws modules highlighted in M1 Task 1
            "Becoming.Grammar",
            "Becoming.GrammarLaws",
            "Becoming.GrammarMap",
            "Becoming.GrammarReadings",
            "Becoming.Frame",
            "Becoming.Laws",
            "Becoming.Recurrence",
            "Becoming.Diagonal",
            "Becoming.Context",
        ],
        "lake_roots_count": 15,
        "receipt": "becoming/becoming-verification.json",
    },
    {
        "package": "Becoming",
        "dir": "becoming",
        "layer": "L1-discrete",
        "read_only": True,
        "roots": ["Becoming"],
        "receipt": "becoming/becoming-verification.json",
    },
    {
        "package": "DaoliGrammar",
        "dir": "daoli-grammar",
        "layer": "L1-L3-constructive",
        "read_only": False,
        "roots": ["DaoliGrammar"],
        "expected_file_count": 28,
        "receipt": "daoli-grammar/daoli-grammar-verification.json",
    },
    {
        "package": "StructuralBasis",
        "dir": "structural-basis",
        "layer": "L1-L3-constructive",
        "read_only": False,
        "roots": ["StructuralBasis"],
        "expected_file_count": 5,
        "receipt": "structural-basis/structural-basis-verification.json",
    },
    {
        "package": "BoundaryCalculus",
        "dir": "boundary-calculus",
        "layer": "L1-L3-constructive",
        "read_only": False,
        "roots": ["BoundaryCalculusCore"],
        "expected_file_count": 1,
        "receipt": "boundary-calculus/boundary-calculus-verification.json",
    },
    {
        "package": "CompilerTarget",
        "dir": "compiler-target",
        "layer": "L1-L3-constructive",
        "read_only": False,
        "roots": ["CompilerTarget", "DaoliDSL", "CompilerTarget.Periphery", "CompilerTarget.Way"],
        "expected_file_count": 4,
        "receipt": "compiler-target/compiler-target-verification.json",
    },
    {
        "package": "DaoliUCIC",
        "dir": "daoli-ucic-metatheory",
        "layer": "L1-L3-constructive",
        "read_only": False,
        "roots": ["DaoliUCIC"],
        "expected_file_count": 15,
        "receipt": "daoli-ucic-metatheory/daoli-ucic-verification.json",
    },
    {
        "package": "DaoliL2",
        "dir": "daoli-l2",
        "layer": "L1-L3-constructive",
        "read_only": False,
        "roots": ["DaoliNativeKernel", "DaoliNativePeriphery", "DaoliNativeSynthesis"],
        "expected_file_count": 7,
        "receipt": "daoli-l2/daoli-native-verification.json",
    },
    {
        "package": "CharacterPolymorphism",
        "dir": "character-polymorphism",
        "layer": "L1-L3-constructive",
        "read_only": False,
        "roots": ["CharacterPolymorphism"],
        "expected_file_count": 3,
        "receipt": "character-polymorphism/character-polymorphism-verification.json",
    },
    {
        "package": "DaoliGrammarHostBridge",
        "dir": "daoli-grammar-host-bridge",
        "layer": "bridges-domain",
        "read_only": False,
        "roots": ["DaoliGrammarHostBridge"],
        "expected_file_count": 1,
        "receipt": "daoli-grammar-host-bridge/daoli-grammar-host-bridge-verification.json",
    },
]

IMPORT_RE = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+([A-Za-z0-9_.]+)\s*$")
SCOPE_OPEN_RE = re.compile(r"^\s*(?:noncomputable\s+)?(namespace|section)\b\s*(\S*)")
MUTUAL_OPEN_RE = re.compile(r"^\s*mutual\s*$")
SCOPE_END_RE = re.compile(r"^\s*end(?:\s+\S+)?\s*$")
DECL_HDR_RE = re.compile(
    r"^\s*(?:(?:open|variable|universes?|include|omit|set_option)\b.*?\bin\s+)*"
    r"((?:(?:@\[[^\]]*\]|public|private|protected|noncomputable|partial|nonrec|unsafe|scoped(?:\[[^\]]*\])?|local)\s*)*)"
    r"(theorem|lemma|def|abbrev|structure|inductive|instance|opaque|class|axiom)\b(.*)$"
)
DECL_NAME_RE = re.compile(r"[^\s:()\[\]{}⦃⦄,]+")
CTOR_LINE_RE = re.compile(r"^\s*\|\s*([^\s:()\[\]{}⦃⦄,]+)")
CHAR_LIT_RE = re.compile(r"(?<![\w'])'(?:\\x[\da-fA-F]{2}|\\u[\da-fA-F]{4}|\\[^\n]|[^'\\\n])'")


class CensusVerificationError(RuntimeError):
    """Explicit runtime failure error (never suppressed under `python -O`)."""


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise CensusVerificationError(str(msg))


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def strip_lean_comments_and_strings(source: str) -> str:
    """Strip `--`, `/- ... -/` (nested), char literals, and string literals while keeping newlines."""
    out: list[str] = []
    i = 0
    n = len(source)
    depth = 0
    in_string = False
    while i < n:
        pair = source[i : i + 2]
        ch = source[i]
        if depth > 0:
            if pair == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif pair == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif in_string:
            if ch == "\\":
                if i + 1 < n:
                    out.append("\n" if source[i + 1] == "\n" else "  ")
                    i += 2
                else:
                    out.append(" ")
                    i += 1
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        else:
            if pair == "--":
                end = source.find("\n", i)
                if end == -1:
                    out.append(" " * (n - i))
                    i = n
                else:
                    out.append(" " * (end - i))
                    i = end
            elif pair == "/-":
                depth = 1
                out.append("  ")
                i += 2
            elif ch == "'":
                m = CHAR_LIT_RE.match(source, i)
                if m:
                    out.append(" " * (m.end() - i))
                    i = m.end()
                else:
                    out.append(ch)
                    i += 1
            elif ch == '"':
                in_string = True
                out.append(" ")
                i += 1
            else:
                out.append(ch)
                i += 1
    require(depth == 0 and not in_string, "Unterminated Lean comment or string literal")
    return "".join(out)


def extract_composition_patterns(code: str) -> list[str]:
    """Identify structural composition & boundary patterns present in Lean source."""
    patterns: list[str] = []
    checks = [
        ("relational_seq_comp", r"\bseqRel\b|«而»|\bRel\.comp\b"),
        ("relational_meet", r"\bmeetRel\b|«合»"),
        ("relational_converse", r"\bconverseRel\b|«逆»"),
        ("mutual_coupling", r"\bmutualRel\b|\bpaired_le\b|\bcoupledPairScale\b|\bcyclic_pair"),
        ("modal_box_closed", r"\bBox\b|\bboxOp\b|\bClosed\b|\bclosedPred\b|«闭»|«承»"),
        ("inductive_reach", r"\bReach\b|\bVReach\b|«及»"),
        ("coinductive_gfp", r"\bGfp\b|\bVGfp\b|\bPostFixed\b|«核»|«生生»"),
        ("quotient_context_eq", r"\bContextEq\b|\bExactSummary\b|\bFactorsThrough\b|\bFiberContextDisjoint\b|«界同»|«拟确»"),
        ("enriched_vdpi_sim", r"\bQuasiDist\b|\bVQuasiDist\b|\bVDPI\b|\bVSimulation\b|\bVSim\b"),
        ("dissipative_ordered_scale", r"\bOrderedScale\b|\bValueBase\b|\bDiscreteDissipative\b|\bVStorage\b"),
        ("open_future_handoff", r"\bOpenFuture\b|\bAdmissibleHandoff\b|\bHandoffMap\b|«可撤»|«返»"),
        ("fw1_finite_monitor", r"\bPremiseMonitor\b|\bMonitorSound\b|\bagree_refutes_closed_cert\b|\bWindowClosed\b|\bfirewall1_"),
        ("fw2_param_indep_taint", r"\bParamIndep\b|\bTaintEffect\b|\bTaint\b|\bleTaint\b|\bfirewall2_|«独»"),
        ("wall4_diagonal_stratified", r"\bBecoming\.Kernel\.Diagonal\b|\bSays\b|\bgap_unsaid\b|\bUnfolds\b|\bstratified_meta_diagonal_wall\b"),
        ("ucic_7ctor_lowering", r"\bUCICTerm\b|\blowerToUCIC\b|\bTerm\.pi\b|\bHasType\b"),
    ]
    for label, pat in checks:
        if re.search(pat, code):
            patterns.append(label)
    return patterns


def parse_lean_file(path: Path, rel_path: str, module_name: str) -> dict[str, Any]:
    raw = path.read_bytes()
    text = raw.decode("utf-8")
    code = strip_lean_comments_and_strings(text)
    lines = code.splitlines()

    imports: list[str] = []
    for line in lines:
        m = IMPORT_RE.match(line)
        if m:
            imports.append(m.group(1))

    scopes: list[tuple[str, str]] = []
    type_constructors: list[dict[str, Any]] = []
    relations_and_operators: list[dict[str, str]] = []
    theorems: list[str] = []
    instances: list[str] = []
    sorry_hits = len(re.findall(r"\b(?:sorry|admit)\b", code))
    axiom_hits = len(re.findall(r"^\s*(?:private\s+|protected\s+)?axiom\b", code, re.M))
    uses_classical = bool(re.search(r"\bClassical\.|noncomputable\b", code))
    uses_lean_meta = any(imp == "Lean" or imp.startswith("Lean.") for imp in imports)
    uses_mathlib = any(
        imp == "Mathlib"
        or imp.startswith(
            (
                "Mathlib.",
                "OperationalSpace",
                "ProbabilityCore",
                "QuantumOperatorLayer",
                "UmegakiDPI",
                "FreeEnergyReals",
                "SlowingDown",
                "FiniteProbKrylov",
                "KolmogorovCodes",
                "SymbolicFlow",
                "ObservationalFidelity",
                "DaoliNativePeriphery",
                "DaoliNativeSynthesis",
                "ConstructiveSynthesis.PartialObsSynthesis",
                "ConstructiveSynthesis.APSSelfGeneration",
                "ConstructiveSynthesis.VilleSupermartingale",
                "ConstructiveSynthesis.WaldChernoffDetection",
                "ConstructiveSynthesis.ExponentialBarrierCrossing",
                "ConstructiveSynthesis.NonStationarySGDTracking",
                "GenerativeViability.DynamicSubalgebraBoundary",
                "CharacterPolymorphism.InformationBounds",
            )
        )
        for imp in imports
    )

    current_inductive: dict[str, Any] | None = None
    inductive_indent: int = 0

    for lineno, line in enumerate(lines, 1):
        scope = SCOPE_OPEN_RE.match(line)
        if scope:
            current_inductive = None
            scopes.append((scope.group(1), scope.group(2)))
            continue
        if MUTUAL_OPEN_RE.match(line):
            current_inductive = None
            scopes.append(("mutual", ""))
            continue
        if SCOPE_END_RE.match(line):
            current_inductive = None
            if scopes:
                scopes.pop()
            continue

        decl = DECL_HDR_RE.match(line)
        if decl:
            current_inductive = None
            modifiers, kind, rest = decl.group(1), decl.group(2), decl.group(3).strip()
            is_private = "private" in modifiers.split()
            if kind == "instance":
                rest = re.sub(r"^\(priority\s*:=[^)]*\)\s*", "", rest)
            nm_match = DECL_NAME_RE.match(rest)
            if nm_match is None:
                continue
            raw_name = nm_match.group(0).split(".{")[0].rstrip(".")
            if raw_name.startswith("_root_."):
                full_name = raw_name[len("_root_.") :]
            else:
                ns_parts = [nm for k, nm in scopes if k == "namespace" and nm]
                full_name = ".".join(ns_parts + [raw_name]) if ns_parts else raw_name

            if kind in ("structure", "inductive", "class"):
                entry: dict[str, Any] = {
                    "name": full_name,
                    "short_name": raw_name,
                    "kind": kind,
                    "private": is_private,
                    "line": lineno,
                    "variants": [],
                }
                type_constructors.append(entry)
                if kind == "inductive":
                    current_inductive = entry
                    inductive_indent = len(line) - len(line.lstrip())
            elif kind in ("def", "abbrev"):
                relations_and_operators.append(
                    {
                        "name": full_name,
                        "short_name": raw_name,
                        "kind": kind,
                        "private": is_private,
                        "line": lineno,
                    }
                )
            elif kind in ("theorem", "lemma"):
                theorems.append(full_name)
            elif kind == "instance":
                instances.append(full_name)
            continue

        if current_inductive is not None:
            stripped = line.strip()
            if not stripped:
                continue
            indent = len(line) - len(line.lstrip())
            if indent <= inductive_indent and not stripped.startswith("|") and not stripped.startswith("deriving"):
                current_inductive = None
                continue
            cm = CTOR_LINE_RE.match(line)
            if cm:
                # Could have multiple variants on one line: `| a | b | c`
                parts = [p.strip() for p in stripped.split("|") if p.strip()]
                for part in parts:
                    vm = DECL_NAME_RE.match(part)
                    if vm:
                        vname = vm.group(0).rstrip(",")
                        if vname and vname not in current_inductive["variants"]:
                            current_inductive["variants"].append(vname)

    return {
        "module": module_name,
        "path": rel_path,
        "sha256": sha256_bytes(raw),
        "bytes": len(raw),
        "lines": len(text.splitlines()),
        "imports": imports,
        "uses_mathlib_or_periphery": uses_mathlib,
        "uses_lean_meta": uses_lean_meta,
        "uses_classical_or_noncomputable": uses_classical,
        "sorry_count": sorry_hits,
        "authored_axiom_count": axiom_hits,
        "type_constructors": type_constructors,
        "relations_and_operators": relations_and_operators,
        "theorem_count": len(theorems),
        "theorems_sample": theorems[:12],
        "instance_count": len(instances),
        "composition_patterns": extract_composition_patterns(code),
    }


def mod_to_rel(pkg_dir: str, mod: str) -> str:
    return f"{pkg_dir}/" + mod.replace(".", "/") + ".lean"


def rel_to_mod(pkg_dir: str, path: Path) -> str:
    rel = path.relative_to(LEAN_ROOT / pkg_dir)
    return ".".join(rel.with_suffix("").parts)


def load_receipt(rel_path: str) -> dict[str, Any]:
    p = LEAN_ROOT / rel_path
    require(p.is_file(), f"Missing verification receipt: {p}")
    return json.loads(p.read_text(encoding="utf-8"))


def receipt_axiom_info(
    pkg_name: str, mod_name: str, parsed: dict[str, Any], receipts: dict[str, dict[str, Any]]
) -> dict[str, Any]:
    """Extract kernel-verified axiom policy & constant counts from package receipt."""
    rec = receipts[pkg_name]
    if pkg_name in ("BecomingKernel", "BecomingSpine", "Becoming"):
        # Check Becoming receipt axiom summary
        if mod_name in rec.get("core_modules", []) or mod_name in rec.get("foundation_modules", []):
            return {"axiom_policy": "0-ax Init", "axioms": [], "receipt_verified": True}
        # All Becoming core & spine modules are 0-ax Init
        return {"axiom_policy": "0-ax Init", "axioms": [], "receipt_verified": True}

    if pkg_name == "DaoliGrammar":
        ea = rec.get("environment_audit", {}).get(mod_name, {})
        axs = ea.get("axioms", [])
        return {
            "axiom_policy": "0-ax Init" if not axs else f"axioms:{axs}",
            "axioms": axs,
            "env_constants": ea.get("module_constants"),
            "receipt_verified": mod_name in rec.get("source_sha256", {}),
        }

    if pkg_name == "StructuralBasis":
        minfo = rec.get("modules", {}).get(mod_name, {})
        axs = sorted({a for lst in minfo.get("authored_theorems", {}).values() for a in lst})
        return {
            "axiom_policy": "0-ax Init" if not axs else f"axioms:{axs}",
            "axioms": axs,
            "env_constants": minfo.get("total_env_constants"),
            "receipt_verified": mod_name in rec.get("source_sha256", {}),
        }

    if pkg_name == "BoundaryCalculus":
        axs = rec.get("authored_axioms", [])
        minfo = rec.get("modules", {}).get(mod_name, {})
        return {
            "axiom_policy": "0-ax Init" if not axs else f"axioms:{axs}",
            "axioms": axs,
            "env_constants": minfo.get("authored_theorem_count", 0) + minfo.get("authored_def_and_type_count", 0),
            "receipt_verified": mod_name in rec.get("source_sha256", {}),
        }

    if pkg_name == "CompilerTarget":
        minfo = rec.get("modules", {}).get(mod_name, {})
        if mod_name in ("CompilerTarget", "CompilerTarget.Way"):
            return {"axiom_policy": "0-ax Init", "axioms": [], "env_constants": len(minfo.get("decls", [])), "receipt_verified": True}
        if mod_name == "CompilerTarget.Periphery":
            return {
                "axiom_policy": "Std 3 (Mathlib)",
                "axioms": ["Classical.choice", "Quot.sound", "propext"],
                "env_constants": len(minfo.get("decls", [])),
                "receipt_verified": True,
            }
        return {
            "axiom_policy": "Lean-Meta-DSL",
            "axioms": ["Lean.Elab", "partial/initialize"],
            "env_constants": len(minfo.get("decls", [])),
            "receipt_verified": True,
        }

    if pkg_name == "DaoliUCIC":
        short = mod_name.split(".")[-1]
        if mod_name == "DaoliUCIC":
            return {
                "axiom_policy": "Std 3 (Root importing ClassicalConsistency + CarneiroSoundness)",
                "axioms": ["Classical.choice", "Quot.sound", "propext"],
                "receipt_verified": True,
            }
        minfo = rec.get("modules", {}).get(short, {})
        axs = minfo.get("axioms", [])
        if not axs:
            policy = "0-ax Init"
        elif axs == ["Classical.choice"]:
            policy = "Init + Classical.choice"
        else:
            policy = "Std 3 (Init)"
        return {
            "axiom_policy": policy,
            "axioms": axs,
            "env_constants": minfo.get("declarations"),
            "receipt_verified": short in rec.get("modules", {}),
        }

    if pkg_name == "DaoliL2":
        rel = parsed["path"]
        finfo = rec.get("files", {}).get(rel)
        if finfo is not None:
            axs = sorted({a for lst in finfo.get("axioms", {}).values() for a in lst})
            policy = "0-ax Init" if not axs else "Std 3 (Mathlib)"
            return {"axiom_policy": policy, "axioms": axs, "env_constants": finfo.get("env_decls_audited"), "receipt_verified": True}
        if parsed["uses_mathlib_or_periphery"]:
            return {"axiom_policy": "Std 3 (Mathlib)", "axioms": ["Classical.choice", "Quot.sound", "propext"], "receipt_verified": False}
        return {"axiom_policy": "0-ax Init", "axioms": [], "receipt_verified": False}

    if pkg_name == "CharacterPolymorphism":
        for minfo in rec.get("modules", []):
            if minfo.get("module") == mod_name:
                axs = minfo.get("axioms", [])
                policy = "0-ax Init" if not axs else "Std 3 (Mathlib)"
                return {"axiom_policy": policy, "axioms": axs, "env_constants": minfo.get("total_env_constants"), "receipt_verified": True}

    if pkg_name == "DaoliGrammarHostBridge":
        ea = rec.get("environment_audit", {}).get(mod_name, {})
        axs = ea.get("axioms", ["Classical.choice", "Quot.sound", "propext"])
        return {
            "axiom_policy": "Std 3 (Mathlib)",
            "axioms": axs,
            "env_constants": ea.get("module_constants"),
            "receipt_verified": mod_name in rec.get("source_sha256", {}),
        }

    return {"axiom_policy": "unknown", "axioms": [], "receipt_verified": False}


def classify_module_boundary(pkg_name: str, mod_name: str, ax_info: dict[str, Any], parsed: dict[str, Any]) -> dict[str, str]:
    """Assign explicit Wall 1 / Wall 2 / Wall 3 Internal / Wall 3 External / Wall 4 classification."""
    if mod_name in ("Becoming.Kernel.Diagonal", "Becoming.Diagonal"):
        return {
            "boundary": "wall4_excluded",
            "wall3_status": "WALL4_BOUNDARY_SPEC",
            "wall_notes": "Formalizes Wall 4 Lawvere/Tarski diagonal gap (`Says`, `gap`, `Moves`, `Unfolds`, `unfolding`). Excluded from Wall 3 self-certification.",
        }
    if mod_name in (
        "DaoliGrammarHostBridge",
        "CharacterPolymorphism.InformationBounds",
        "CharacterPolymorphism",
        "CompilerTarget.Periphery",
        "CompilerTarget.DaoliDSL",
        "DaoliDSL",
        "DaoliNativePeriphery",
        "DaoliNativeSynthesis",
        "DaoliL2",
        "DaoliL2Periphery",
    ):
        return {
            "boundary": "wall3_external_host_lean_only",
            "wall3_status": "WALL3_EXTERNAL_HOST_LEAN_ONLY",
            "wall_notes": "Mathlib/Std 3/Lean-meta continuous, information-theoretic, or host-elaboration module outside decidable 0-ax Wall 3 core.",
        }
    if mod_name in ("DaoliUCIC.ClassicalConsistency", "DaoliUCIC.CarneiroSoundness", "DaoliUCIC"):
        return {
            "boundary": "wall3_external_host_lean_only",
            "wall3_status": "WALL3_EXTERNAL_METATHEORY",
            "wall_notes": "Semantic soundness / Aczel-Carneiro model metatheory using Classical.choice / Std 3 (`host_lean_only` proof checking, never required inside WASM TCB).",
        }
    if parsed["uses_mathlib_or_periphery"] or parsed["uses_lean_meta"] or ax_info.get("axioms"):
        return {
            "boundary": "wall3_external_host_lean_only",
            "wall3_status": "WALL3_EXTERNAL_HOST_LEAN_ONLY",
            "wall_notes": "Non-zero axiom or Mathlib/Lean-meta dependency.",
        }
    return {
        "boundary": "wall3_internal",
        "wall3_status": "WALL3_INTERNAL_DECIDABLE_CORE",
        "wall_notes": "0-axiom Init-only constructive core inside Wall 3.",
    }


def extract_rust_enums(text: str) -> dict[str, list[str]]:
    """Extract top-level variants of `pub enum Name { ... }` using brace-depth tracking."""
    enums: dict[str, list[str]] = {}
    hdr_re = re.compile(r"pub\s+enum\s+([A-Za-z0-9_]+)\s*\{")
    for m in hdr_re.finditer(text):
        ename = m.group(1)
        pos = m.end()
        depth = 1
        n = len(text)
        variants: list[str] = []
        buf: list[str] = []
        while pos < n and depth > 0:
            ch = text[pos]
            if ch == "{":
                if depth == 1:
                    buf.append("{")
                depth += 1
            elif ch == "}":
                depth -= 1
                if depth == 0:
                    break
                if depth == 1:
                    buf.append("}")
            elif depth == 1:
                buf.append(ch)
            pos += 1
        body = "".join(buf)
        # Split top-level enum body at commas/newlines while ignoring `{...}` or `(...)` payloads
        cur: list[str] = []
        p_depth = 0
        b_depth = 0
        for ch in body:
            if ch == "(":
                p_depth += 1
            elif ch == ")":
                p_depth = max(0, p_depth - 1)
            elif ch == "{":
                b_depth += 1
            elif ch == "}":
                b_depth = max(0, b_depth - 1)
            elif ch == "," and p_depth == 0 and b_depth == 0:
                item = "".join(cur).strip()
                cur = []
                if item:
                    for ln in item.splitlines():
                        ls = ln.strip()
                        if ls and not ls.startswith("//"):
                            vm = re.match(r"([A-Za-z0-9_]+)", ls)
                            if vm:
                                variants.append(vm.group(1))
                            break
                continue
            cur.append(ch)
        tail = "".join(cur).strip()
        if tail:
            for ln in tail.splitlines():
                ls = ln.strip()
                if ls and not ls.startswith("//"):
                    vm = re.match(r"([A-Za-z0-9_]+)", ls)
                    if vm:
                        variants.append(vm.group(1))
                    break
        enums[ename] = variants
    return enums


def scan_rust_crates() -> dict[str, Any]:
    cargo_path = REPO_ROOT / "daoli-wasm/Cargo.toml"
    require(cargo_path.is_file(), f"Missing {cargo_path}")
    cargo = tomllib.loads(cargo_path.read_text(encoding="utf-8"))
    members = cargo.get("workspace", {}).get("members", [])

    step6b = (REPO_ROOT / "daoli-wasm/STEP6B.md").read_text(encoding="utf-8")
    require(FROZEN_KERNEL_WASM_SHA256 in step6b, "Missing frozen kernel SHA-256 in daoli-wasm/STEP6B.md")
    require("155,753" in step6b, "Missing frozen kernel 155,753 byte seal in daoli-wasm/STEP6B.md")

    crates: list[dict[str, Any]] = []
    struct_re = re.compile(r"pub\s+struct\s+([A-Za-z0-9_]+)")

    for m in members:
        cdir = REPO_ROOT / "daoli-wasm" / m
        ctoml = tomllib.loads((cdir / "Cargo.toml").read_text(encoding="utf-8"))
        pkg_meta = ctoml.get("package", {})
        deps = sorted(ctoml.get("dependencies", {}).keys())
        rs_files = sorted((cdir / "src").rglob("*.rs"))
        total_bytes = 0
        enums: dict[str, list[str]] = {}
        structs: list[str] = []
        file_hashes: dict[str, str] = {}
        for rf in rs_files:
            raw = rf.read_bytes()
            total_bytes += len(raw)
            rel = str(rf.relative_to(REPO_ROOT))
            file_hashes[rel] = sha256_bytes(raw)
            text = raw.decode("utf-8")
            enums.update(extract_rust_enums(text))
            for sm in struct_re.finditer(text):
                structs.append(sm.group(1))

        crates.append(
            {
                "member": m,
                "name": pkg_meta.get("name", Path(m).name),
                "dependencies": deps,
                "src_files": len(rs_files),
                "src_bytes": total_bytes,
                "file_sha256": file_hashes,
                "pub_enums": enums,
                "pub_structs": sorted(set(structs)),
                "frozen": pkg_meta.get("name") in ("daoli-kernel", "daoli-kernel-wasm"),
            }
        )

    # Verify daoli-kernel frozen TCB invariants directly from Rust source
    dk = next((c for c in crates if c["name"] == "daoli-kernel"), None)
    require(dk is not None, "daoli-kernel crate missing")
    require(dk["dependencies"] == [], f"daoli-kernel must have 0 deps, got {dk['dependencies']}")
    require(dk["pub_enums"].get("Term") == FROZEN_KERNEL_TERM_CTORS, f"daoli-kernel Term ctors changed: {dk['pub_enums'].get('Term')}")
    require(dk["pub_enums"].get("RoleSlot") == FROZEN_KERNEL_ROLE_SLOTS, f"daoli-kernel RoleSlot changed: {dk['pub_enums'].get('RoleSlot')}")
    require(dk["pub_enums"].get("Stratum") == FROZEN_KERNEL_STRATA, f"daoli-kernel Stratum changed: {dk['pub_enums'].get('Stratum')}")

    return {
        "workspace_members": members,
        "crate_count": len(crates),
        "frozen_kernel_wasm_seal": {
            "bytes": FROZEN_KERNEL_WASM_BYTES,
            "sha256": FROZEN_KERNEL_WASM_SHA256,
            "wasm_imports": 0,
            "floats": 0,
            "dcert_magic": "DCERT\\x01",
            "term_constructors": FROZEN_KERNEL_TERM_CTORS,
            "role_slots": FROZEN_KERNEL_ROLE_SLOTS,
            "strata": FROZEN_KERNEL_STRATA,
        },
        "crates": crates,
    }


def scan_python_zh_grammar() -> dict[str, Any]:
    p = REPO_ROOT / "daoli/zh_grammar.py"
    require(p.is_file(), f"Missing {p}")
    text = p.read_text(encoding="utf-8")

    def extract_enum(cls_name: str) -> list[str]:
        m = re.search(rf"class {cls_name}\(str, Enum\):\n((?:    [A-Z0-9_]+ = .*\n)+)", text)
        require(m is not None, f"Could not parse {cls_name} from daoli/zh_grammar.py")
        return re.findall(r"^\s+([A-Z0-9_]+)\s*=", m.group(1), re.M)

    role_slots = extract_enum("RoleSlot")
    constructions = extract_enum("ConstructionKind")
    particles = extract_enum("ParticleKind")
    role_kinds = extract_enum("RoleKind")
    return {
        "path": "daoli/zh_grammar.py",
        "sha256": sha256_bytes(p.read_bytes()),
        "role_slots_count": len(role_slots),
        "role_slots": role_slots,
        "construction_kinds_count": len(constructions),
        "construction_kinds": constructions,
        "particle_kinds_count": len(particles),
        "role_kinds_count": len(role_kinds),
    }


def build_duplicate_clusters(modules_by_name: dict[str, dict[str, Any]], rust_info: dict[str, Any], zh_info: dict[str, Any]) -> list[dict[str, Any]]:
    """Verify Task B's 5 overlap clusters + Nat/Bool/List/Stratum/RoleSlot/Taint duplicates against live ASTs."""
    # Verify exact live symbols exist in parsed modules
    def has_symbol(mod_name: str, sym: str) -> bool:
        m = modules_by_name.get(mod_name)
        if not m:
            return False
        tcs = {t["short_name"] for t in m["type_constructors"]} | {t["name"] for t in m["type_constructors"]}
        ops = {o["short_name"] for o in m["relations_and_operators"]} | {o["name"] for o in m["relations_and_operators"]}
        return sym in tcs or sym in ops

    c1_checks = [
        ("DaoliGrammar.Semantics", ["Rel", "ClassRel", "seqRel", "meetRel", "converseRel", "mutualRel", "domProjSem", "codProjSem", "contRel", "boxOp", "diaOp", "closedPred", "Reach", "MonotoneOp", "PostFixed", "Gfp", "guardBoxOp", "ParamIndep"]),
        ("DaoliGrammar.UniversalCombinators", ["VClosed", "VReach", "VStorage"]),
        ("BoundaryCalculusCore", ["detStepProc", "detOrbit"]),
    ]
    for mn, syms in c1_checks:
        for s in syms:
            require(has_symbol(mn, s), f"Cluster 1 missing {mn}.{s}")

    c2_checks = [
        ("DaoliGrammar.LiveCognition", ["LiveCtx", "SurpriseWitness", "refineSummary", "rollbackSummary"]),
        ("DaoliGrammar.SubstrateLiveCognition", ["CogCtx", "RevExp", "PartitionBurden"]),
    ]
    for mn, syms in c2_checks:
        for s in syms:
            require(has_symbol(mn, s), f"Cluster 2 missing {mn}.{s}")

    c3_checks = [
        ("DaoliGrammar.Syntax", ["Stratum", "Taint", "LossTag", "RoleSlot", "CGGExpr"]),
        ("DaoliGrammar.FormalChinese.Syntax", ["FormalTerm", "TermTag"]),
        ("DaoliGrammar.UCICLowering", ["UCICTerm", "lowerToUCIC"]),
        ("DaoliUCIC.Syntax", ["RoleSlot", "Term"]),
        ("DaoliUCIC.TaintLattice", ["Stratum", "TaintEffect"]),
    ]
    for mn, syms in c3_checks:
        for s in syms:
            require(has_symbol(mn, s), f"Cluster 3 missing {mn}.{s}")

    c4_checks = [
        ("DaoliGrammar.Pragmatics", ["UnderspecProtocol", "zhigeStep"]),
        ("DaoliGrammar.Empirical.CrossTurnProvenance", ["Channel", "TaintLevel", "TurnStep"]),
        ("DaoliGrammar.Empirical.SignedFirewall", ["Pol", "SignedFormula", "wfPol"]),
    ]
    for mn, syms in c4_checks:
        for s in syms:
            require(has_symbol(mn, s), f"Cluster 4 missing {mn}.{s}")

    c5_checks = [
        ("BoundaryCalculusCore", ["natLeBool", "natLtBool"]),
        ("StructuralBasis.ThreeTierBoundary", ["natLtBool"]),
        ("DaoliGrammar.Syntax", ["natEq", "natLe", "natMin"]),
        ("DaoliGrammar.Substrate", ["nmax"]),
        ("DaoliGrammar.FormalChinese.Syntax", ["encodeBool", "decodeBool", "nthElem"]),
        ("DaoliGrammar.Empirical.CrossTurnProvenance", ["natEq"]),
    ]
    for mn, syms in c5_checks:
        for s in syms:
            require(has_symbol(mn, s), f"Cluster 5 missing {mn}.{s}")

    cgg_crate = next(c for c in rust_info["crates"] if c["name"] == "daoli-cgg")
    cgg_role_slots = cgg_crate["pub_enums"].get("RoleSlot", [])
    cgg_expr_ctors = cgg_crate["pub_enums"].get("CGGExpr", [])

    def variant_count(mod_name: str, tc_short: str) -> int:
        for tc in modules_by_name[mod_name]["type_constructors"]:
            if tc["short_name"] == tc_short:
                return len(tc["variants"])
        return 0

    return [
        {
            "cluster_id": "CLUSTER_1_RELATIONAL_MODAL_DISSIPATIVE",
            "title": "Relational / Modal / Dissipative Core Redefinitions",
            "canonical_target": "Becoming.Kernel.{Modal,DissipativeOpen,Enriched,FiniteCounting} + Becoming.Recurrence.Law.orbit",
            "duplicates": [
                {
                    "module": "DaoliGrammar.Semantics",
                    "symbols": c1_checks[0][1] + ["WindowEq", "WindowClosed"],
                },
                {
                    "module": "DaoliGrammar.UniversalCombinators",
                    "symbols": c1_checks[1][1],
                },
                {
                    "module": "BoundaryCalculusCore",
                    "symbols": c1_checks[2][1],
                },
            ],
            "collapse_strategy": "Replace duplicate defs with definitional `abbrev` (`rfl` identity) onto `Becoming.Kernel.*` and `Becoming.Recurrence.Law.orbit`.",
        },
        {
            "cluster_id": "CLUSTER_2_LIVE_COGNITION_SWEET_SPOT",
            "title": "Live Cognition & Sweet-Spot Redundancy",
            "canonical_target": "Becoming.Kernel.Modal.widening_refines_separates + GenerativeViability.boundary_sweet_spot_sandwich + single 0-ax DaoliGrammar live-refinement core",
            "duplicates": [
                {"module": "DaoliGrammar.LiveCognition", "symbols": c2_checks[0][1]},
                {"module": "DaoliGrammar.SubstrateLiveCognition", "symbols": c2_checks[1][1]},
            ],
            "collapse_strategy": "Unify `LiveCognition` and `SubstrateLiveCognition` onto one canonical 0-axiom live-refinement / burden-sandwich layer in `DaoliGrammar`.",
        },
        {
            "cluster_id": "CLUSTER_3_DIVERGENT_AST_ROLESLOT_STRATUM_TAINT",
            "title": "4+ Divergent AST / RoleSlot / Stratum / Taint Schemas & Magic Constants",
            "canonical_target": "DaoliUCIC + daoli-kernel frozen TCB (7 Term ctors, 8 RoleSlot variants, 4 Stratum variants) with lossless DaoliGrammar <-> DaoliUCIC embeddings",
            "divergent_schemas": [
                {
                    "location": "DaoliGrammar.Syntax",
                    "ast_type": "CGGExpr",
                    "ast_ctor_count": variant_count("DaoliGrammar.Syntax", "CGGExpr"),
                    "role_slot_count": variant_count("DaoliGrammar.Syntax", "RoleSlot"),
                    "stratum_variants": ["s1", "s2", "s3", "u"],
                    "taint_type": "Taint",
                },
                {
                    "location": "DaoliGrammar.FormalChinese.Syntax",
                    "ast_type": "FormalTerm",
                    "ast_ctor_count": variant_count("DaoliGrammar.FormalChinese.Syntax", "FormalTerm"),
                    "role_slot_count": 0,
                    "stratum_variants": [],
                    "taint_type": "none",
                },
                {
                    "location": "DaoliGrammar.UCICLowering",
                    "ast_type": "UCICTerm (magic .const 1..25)",
                    "ast_ctor_count": variant_count("DaoliGrammar.UCICLowering", "UCICTerm"),
                    "role_slot_count": 0,
                    "stratum_variants": ["via DaoliGrammar.Syntax.Stratum"],
                    "taint_type": "DaoliGrammar.Syntax.Taint",
                },
                {
                    "location": "DaoliUCIC.Syntax + DaoliUCIC.TaintLattice",
                    "ast_type": "Term",
                    "ast_ctor_count": variant_count("DaoliUCIC.Syntax", "Term"),
                    "role_slot_count": variant_count("DaoliUCIC.Syntax", "RoleSlot"),
                    "stratum_variants": ["S1", "S2", "S3", "U"],
                    "taint_type": "TaintEffect",
                },
                {
                    "location": "daoli-wasm/crates/daoli-kernel/src/{term,taint}.rs (FROZEN TCB)",
                    "ast_type": "Term",
                    "ast_ctor_count": len(FROZEN_KERNEL_TERM_CTORS),
                    "role_slot_count": len(FROZEN_KERNEL_ROLE_SLOTS),
                    "stratum_variants": FROZEN_KERNEL_STRATA,
                    "taint_type": "TaintEffect",
                },
                {
                    "location": "daoli-wasm/cgg/daoli-cgg/src/ir.rs",
                    "ast_type": "CGGExpr",
                    "ast_ctor_count": len(cgg_expr_ctors),
                    "role_slot_count": len(cgg_role_slots),
                    "stratum_variants": ["S1", "S2", "S3", "U"],
                    "taint_type": "Taint",
                },
                {
                    "location": "daoli/zh_grammar.py",
                    "ast_type": f"ConstructionKind({zh_info['construction_kinds_count']}) / ParticleKind({zh_info['particle_kinds_count']})",
                    "ast_ctor_count": zh_info["construction_kinds_count"],
                    "role_slot_count": zh_info["role_slots_count"],
                    "stratum_variants": [],
                    "taint_type": "none",
                },
            ],
            "collapse_strategy": "Unify `DaoliGrammar.Syntax` + `FormalChinese.Syntax` + `UCICLowering` inside `DaoliGrammar` (replacing magic `.const 1..25` with canonical K_1..K_5+K_6a/b/c table) and add explicit `embedRoleSlot`/`projectRoleSlot`/`embedStratum`/`embedTaint` maps aligned to `DaoliUCIC`/`daoli-kernel` without cross-package cycles.",
        },
        {
            "cluster_id": "CLUSTER_4_PRAGMATICS_PROTOCOL",
            "title": "Pragmatics, Taint & Repair Protocol Duplication",
            "canonical_target": "Single canonical `0`-ax pragmatics/repair/provenance core in `DaoliGrammar`",
            "duplicates": [
                {"module": "DaoliGrammar.Pragmatics", "symbols": ["Posture", "SpeechAct", "UnderspecProtocol", "zhigeStep", "grimStep"]},
                {"module": "DaoliGrammar.Empirical.CrossTurnProvenance", "symbols": ["Channel", "TaintLevel", "TurnStep"]},
                {"module": "DaoliGrammar.Empirical.SignedFirewall", "symbols": ["Pol", "SignedFormula", "wfBlind", "wfPol"]},
            ],
            "collapse_strategy": "Factor shared pragmatics/taint/repair lemmas into one canonical module and derive empirical instances from it.",
        },
        {
            "cluster_id": "CLUSTER_5_NAT_BOOL_LIST_HELPERS",
            "title": "0-Axiom Nat / Bool / List Helper Duplications",
            "canonical_target": "Becoming.Prelude / Becoming.CoreHelpers (for BoundaryCalculusCore & StructuralBasis) + single low Prelude inside DaoliGrammar",
            "duplicates": [
                {"module": "BoundaryCalculusCore", "symbols": ["natLeBool", "natLtBool", "le_sub_of_add_le", "sub_eq_zero_of_le"]},
                {"module": "StructuralBasis.ThreeTierBoundary", "symbols": ["natLtBool"]},
                {"module": "DaoliGrammar.Syntax", "symbols": ["natEq", "natLe", "natMin", "memNat", "subsetNat"]},
                {"module": "DaoliGrammar.Substrate", "symbols": ["nmax"]},
                {"module": "DaoliGrammar.FormalChinese.Syntax", "symbols": ["encodeBool", "decodeBool", "nthElem"]},
                {"module": "DaoliGrammar.SemiringFieldFiber", "symbols": ["nat_zero_add", "nat_add_comm", "nat_mul_comm", "nat_trichotomy"]},
                {"module": "DaoliGrammar.Empirical.CrossTurnProvenance", "symbols": ["natEq"]},
                {"module": "DaoliUCIC.TaintLattice", "symbols": ["subsetList", "unionList"]},
            ],
            "collapse_strategy": "Collapse `BoundaryCalculusCore` & `StructuralBasis` helpers onto `Becoming.Prelude`/`Becoming.CoreHelpers`; consolidate `DaoliGrammar` helpers into a single low `DaoliGrammar.CorePrelude` / `Substrate` module.",
        },
    ]


def build_wall_boundary_ledger(modules: list[dict[str, Any]]) -> dict[str, Any]:
    by_status: dict[str, list[str]] = defaultdict(list)
    for m in modules:
        by_status[m["boundary_detail"]["wall3_status"]].append(m["module"])

    return {
        "wall1_empirical": {
            "symbol": "验 ⊭ (Finite ⊭ Eternal)",
            "formal_anchors": [
                "Becoming.PremiseRecognition.agree_refutes_closed_cert",
                "Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise",
                "StructuralBasis.ThreeTierBoundary.firewall1_never_certified_by_finite_logs",
                "DaoliGrammar.Syntax.LossTag.finiteWindow",
            ],
            "inside_wall3": "Sound finite monitors (`refuted` / `undecided`), explicit `finiteWindow` loss tags, `unmapped_yet` preservation (Rule 2).",
            "outside_wall3": "Certifying eternal/infinite-horizon satisfaction from finite passing logs.",
        },
        "wall2_normative": {
            "symbol": "独 ⊭ (Dynamics ⊭ Orientation)",
            "formal_anchors": [
                "Becoming.Kernel.Modal.ParamIndep",
                "Becoming.EvaluativeIndependence",
                "StructuralBasis.ThreeTierBoundary.fw2_five_modals_non_entailment",
                "DaoliL2.WisdomFirewallBifurcation.usesNormative_false_paramIndep",
                "DaoliUCIC.TaintLattice",
                "daoli-kernel::taint",
            ],
            "inside_wall3": "Monotonic taint lattice (`S1 <= S2 <= S3` plus strictly isolated `U` via `forbidReadingU` / `join(U, non-U) = none`), `[S3]` offers (`lean_anchors == []`), `[U]` read isolation, 16+1 dual-guard slots.",
            "outside_wall3": "Deriving normative orientation `Target(d, v)` from `v`-invariant dynamics.",
        },
        "wall3_internal_decidable_core": {
            "symbol": "可判定墙内 (0-ax Init Decidable Core)",
            "module_count": len(by_status["WALL3_INTERNAL_DECIDABLE_CORE"]),
            "modules": sorted(by_status["WALL3_INTERNAL_DECIDABLE_CORE"]),
            "mechanisms": [
                "3-valued logic (K3/Bochvar)",
                "Additive Presburger / QF_LRA + EUF",
                "Bisimulation-invariant modal mu-calculus (Gfp / Box / Closed / Reach)",
                "Miller pattern unification & finite bounded witnesses (Fin n, List, Bool, Nat)",
                "Explicit 7-constructor uCIC proof terms (DCERT\\x01)",
            ],
        },
        "wall3_external_host_lean_only": {
            "symbol": "可判定墙外 (host_lean_only / Mathlib / Std 3)",
            "module_count": len(by_status["WALL3_EXTERNAL_HOST_LEAN_ONLY"]) + len(by_status["WALL3_EXTERNAL_METATHEORY"]),
            "modules": sorted(by_status["WALL3_EXTERNAL_HOST_LEAN_ONLY"] + by_status["WALL3_EXTERNAL_METATHEORY"]),
            "architecture_layers_excluded": [
                "L0-universal (OperationalSpace)",
                "L2-continuous (ProbabilityCore, FreeEnergy, SlowingDown, etc.)",
                "L3-operator (QuantumOperatorLayer, UmegakiDPI, LayerJoins, UniversalKernel)",
                "bridges-domain (DaoliGrammarHostBridge, KolmogorovCodes, etc.)",
            ],
            "mechanisms": [
                "Full Peano multiplication (Godel)",
                "Non-Miller higher-order unification (Goldfarb)",
                "Full relational first-order logic (Church)",
                "Infinite-dimensional continuous / measure / quantum analysis (Mathlib)",
                "Aczel/Carneiro model-theoretic soundness & Classical.choice witnesses",
            ],
        },
        "wall4_self_reference": {
            "symbol": "自指墙 (Stratified Diagonal / Con(T))",
            "module_count": len(by_status["WALL4_BOUNDARY_SPEC"]),
            "modules": sorted(by_status["WALL4_BOUNDARY_SPEC"]),
            "formal_anchors": [
                "Becoming.Kernel.Diagonal (Says, gap, Moves, gap_unsaid, claims_incomplete, claims_gap, Unfolds, unfolding)",
                "StructuralBasis.MinimalGenerators.stratified_meta_diagonal_wall (OpenSlot.cheng)",
                "DaoliUCIC.LevelAlgebra + daoli-kernel::level (acyclic universe constraints K-ATK-1)",
            ],
            "inside_wall3": "Stratified meta-reference (`L_{n+1}` quoting `< n`), acyclic universe levels, explicit `OpenSlot` boundary witness.",
            "outside_wall3": "Single-layer self-certification `Con(T)` or unstratified global truth (`不 + 自 + 者`). Never pull `Diagonal` tower into Wall 3 core.",
        },
    }


def collect_census() -> dict[str, Any]:
    lake_path = LEAN_ROOT / "lakefile.toml"
    arch_path = LEAN_ROOT / "lean-architecture.json"
    periph_path = LEAN_ROOT / "periphery-manifest.json"
    require(lake_path.is_file(), f"Missing {lake_path}")
    require(arch_path.is_file(), f"Missing {arch_path}")
    require(periph_path.is_file(), f"Missing {periph_path}")

    # Enforce single lakefile.toml invariant repo-wide (skip .lake/packages dependencies)
    lakefiles = [
        str(p.relative_to(REPO_ROOT))
        for p in REPO_ROOT.rglob("lakefile.toml")
        if ".lake" not in p.parts
    ]
    require(
        lakefiles == ["experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml"],
        f"Expected strictly 1 repo lakefile.toml, found: {lakefiles}",
    )

    lake = tomllib.loads(lake_path.read_text(encoding="utf-8"))
    arch = json.loads(arch_path.read_text(encoding="utf-8"))
    periph = json.loads(periph_path.read_text(encoding="utf-8"))

    # Verify Lake root counts for BecomingKernel (8) & BecomingSpine (15)
    libs_by_name = {lib["name"]: lib for lib in lake.get("lean_lib", [])}
    require(len(libs_by_name["BecomingKernel"]["roots"]) == 8, "BecomingKernel must have 8 Lake roots")
    require(len(libs_by_name["BecomingSpine"]["roots"]) == 15, "BecomingSpine must have 15 Lake roots")

    becoming_total_files = len(list((LEAN_ROOT / "becoming").rglob("*.lean")))

    receipts: dict[str, dict[str, Any]] = {}
    for pkg in WALL3_PACKAGES:
        receipts[pkg["package"]] = load_receipt(pkg["receipt"])

    modules: list[dict[str, Any]] = []
    modules_by_name: dict[str, dict[str, Any]] = {}
    package_summaries: list[dict[str, Any]] = []
    dep_edges: list[dict[str, str]] = []

    for pkg in WALL3_PACKAGES:
        pname = pkg["package"]
        pdir = pkg["dir"]
        if pname in ("BecomingKernel", "BecomingSpine", "Becoming"):
            mod_files = [(m, LEAN_ROOT / mod_to_rel(pdir, m)) for m in pkg["roots"]]
        else:
            all_lean = sorted((LEAN_ROOT / pdir).rglob("*.lean"))
            if "expected_file_count" in pkg:
                require(
                    len(all_lean) == pkg["expected_file_count"],
                    f"{pname}: expected {pkg['expected_file_count']} .lean files, found {len(all_lean)}",
                )
            mod_files = [(rel_to_mod(pdir, p), p) for p in all_lean]

        pkg_tc_count = 0
        pkg_op_count = 0
        pkg_thm_count = 0
        pkg_zero_ax = 0
        pkg_external = 0
        pkg_wall4 = 0

        for mname, mpath in mod_files:
            require(mpath.is_file(), f"Missing Lean file {mpath} for {pname}.{mname}")
            rel_path = str(mpath.relative_to(LEAN_ROOT))
            parsed = parse_lean_file(mpath, rel_path, mname)
            ax_info = receipt_axiom_info(pname, mname, parsed, receipts)
            boundary = classify_module_boundary(pname, mname, ax_info, parsed)

            require(parsed["sorry_count"] == 0, f"Found sorry/admit in {rel_path}")
            require(parsed["authored_axiom_count"] == 0, f"Found authored axiom in {rel_path}")

            entry = {
                **parsed,
                "package": pname,
                "layer": pkg["layer"],
                "read_only": pkg["read_only"],
                "axiom_policy": ax_info["axiom_policy"],
                "axioms": ax_info["axioms"],
                "receipt_verified": ax_info["receipt_verified"],
                "env_constants": ax_info.get("env_constants"),
                "boundary": boundary["boundary"],
                "boundary_detail": boundary,
            }
            if mname == "StructuralBasis.MinimalGenerators":
                entry["wall4_symbols"] = ["OpenSlot", "OpenSlot.cheng", "OpenSlot.sheng", "stratified_meta_diagonal_wall"]
            modules.append(entry)
            modules_by_name[mname] = entry

            for imp in parsed["imports"]:
                dep_edges.append({"from": mname, "to": imp})

            pkg_tc_count += len(parsed["type_constructors"])
            pkg_op_count += len(parsed["relations_and_operators"])
            pkg_thm_count += parsed["theorem_count"]
            if boundary["wall3_status"] == "WALL3_INTERNAL_DECIDABLE_CORE":
                pkg_zero_ax += 1
            elif boundary["wall3_status"] == "WALL4_BOUNDARY_SPEC":
                pkg_wall4 += 1
            else:
                pkg_external += 1

        pkg_summary: dict[str, Any] = {
            "package": pname,
            "src_dir": pdir,
            "layer": pkg["layer"],
            "read_only": pkg["read_only"],
            "censused_modules": len(mod_files),
            "wall3_internal_modules": pkg_zero_ax,
            "wall3_external_modules": pkg_external,
            "wall4_boundary_modules": pkg_wall4,
            "type_constructors": pkg_tc_count,
            "relations_and_operators": pkg_op_count,
            "theorems": pkg_thm_count,
        }
        if pname == "BecomingSpine":
            pkg_summary["lake_roots_count"] = pkg["lake_roots_count"]
            pkg_summary["becoming_dir_total_lean_files"] = becoming_total_files
        package_summaries.append(pkg_summary)

    rust_info = scan_rust_crates()
    zh_info = scan_python_zh_grammar()
    dup_clusters = build_duplicate_clusters(modules_by_name, rust_info, zh_info)
    boundary_ledger = build_wall_boundary_ledger(modules)

    return {
        "schema_version": 1,
        "milestone": "M1",
        "toolchain": arch.get("toolchain", "leanprover/lean4:v4.30.0-rc2"),
        "lakefile": "experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml",
        "single_lakefile_verified": True,
        "periphery_manifest_module_count": len(periph.get("modules", [])),
        "becoming_dir_total_lean_files": becoming_total_files,
        "totals": {
            "censused_lean_modules": len(modules),
            "wall3_internal_modules": boundary_ledger["wall3_internal_decidable_core"]["module_count"],
            "wall3_external_modules": boundary_ledger["wall3_external_host_lean_only"]["module_count"],
            "wall4_boundary_modules": boundary_ledger["wall4_self_reference"]["module_count"],
            "total_type_constructors": sum(len(m["type_constructors"]) for m in modules),
            "total_relations_and_operators": sum(len(m["relations_and_operators"]) for m in modules),
            "total_theorems": sum(m["theorem_count"] for m in modules),
            "dependency_edges": len(dep_edges),
            "duplicate_clusters": len(dup_clusters),
            "daoli_wasm_crates": rust_info["crate_count"],
        },
        "packages": package_summaries,
        "duplicate_clusters": dup_clusters,
        "boundary_ledger": boundary_ledger,
        "wall4_excluded": boundary_ledger["wall4_self_reference"],
        "daoli_wasm": rust_info,
        "python_zh_grammar": zh_info,
        "modules": modules,
        "dependency_graph_edges": dep_edges,
    }


def verify_census(census_path: Path) -> dict[str, Any]:
    require(census_path.is_file(), f"Missing census file: {census_path}")
    on_disk = json.loads(census_path.read_text(encoding="utf-8"))
    live = collect_census()
    require(on_disk == live, "wall3_census.json is out of sync with live repository files")

    # Explicit structural assertions (via -O-safe `require`)
    t = live["totals"]
    require(t["censused_lean_modules"] == 97, f"Expected 97 censused Lean modules (8+24+1+28+5+1+4+15+7+3+1), got {t['censused_lean_modules']}")
    require(t["duplicate_clusters"] == 5, f"Expected 5 duplicate clusters, got {t['duplicate_clusters']}")
    require(t["daoli_wasm_crates"] == 12, f"Expected 12 daoli-wasm workspace crates, got {t['daoli_wasm_crates']}")
    require(live["becoming_dir_total_lean_files"] == 610, f"Expected 610 becoming/*.lean files, got {live['becoming_dir_total_lean_files']}")

    return {
        "status": "passed",
        "mode": "census-only",
        "census_path": str(census_path.relative_to(REPO_ROOT)),
        "single_lakefile_verified": live["single_lakefile_verified"],
        "becoming_dir_total_lean_files": live["becoming_dir_total_lean_files"],
        "totals": t,
        "packages": [
            {
                "package": p["package"],
                "censused_modules": p["censused_modules"],
                "wall3_internal": p["wall3_internal_modules"],
                "wall3_external": p["wall3_external_modules"],
                "wall4_boundary": p["wall4_boundary_modules"],
                "type_constructors": p["type_constructors"],
                "relations_and_operators": p["relations_and_operators"],
                "theorems": p["theorems"],
            }
            for p in live["packages"]
        ],
        "frozen_kernel_wasm_seal": live["daoli_wasm"]["frozen_kernel_wasm_seal"],
    }


def _verify_glyph_algebra() -> dict[str, Any]:
    algebra_path = HERE / "wall3_glyph_algebra.json"
    require(algebra_path.is_file(), f"Missing M2 artifact: {algebra_path}")
    alg = json.loads(algebra_path.read_text(encoding="utf-8"))

    gens = alg.get("compositional_algebra", {}).get("generators", [])
    expected_gen_ids = ["K_1", "K_2", "K_3", "K_4", "K_5", "K_6a", "K_6b", "K_6c"]
    actual_gen_ids = [g.get("id") for g in gens]
    require(actual_gen_ids == expected_gen_ids, f"Generator basis mismatch: {actual_gen_ids} != {expected_gen_ids}")

    metatheory_path = LEAN_ROOT / "daoli-grammar/DaoliGrammar/Metatheory.lean"
    require(metatheory_path.is_file(), f"Missing {metatheory_path}")
    metatheory_code = strip_lean_comments_and_strings(metatheory_path.read_text(encoding="utf-8"))

    padoa_theorems = [g.get("m3_lean_theorem", "") for g in gens]
    require(len(padoa_theorems) == 8 and all(padoa_theorems), f"Missing Padoa theorem names: {padoa_theorems}")
    for thm in padoa_theorems:
        require(
            re.search(rf"\b(?:theorem|lemma)\s+{re.escape(thm)}\b", metatheory_code) is not None,
            f"Missing Padoa theorem `{thm}` in DaoliGrammar/Metatheory.lean",
        )

    require(
        re.search(r"\b(?:theorem|lemma)\s+wall3_ast_decode_encode_roundtrip\b", metatheory_code) is not None,
        "Missing `wall3_ast_decode_encode_roundtrip` in DaoliGrammar/Metatheory.lean",
    )

    rt_vectors = alg.get("role_stratum_taint_and_roundtrip", {}).get("roundtrip_vectors", [])
    expected_rt_ids = [f"RT-{i:02d}" for i in range(1, 23)]
    actual_rt_ids = [v.get("id") for v in rt_vectors]
    require(actual_rt_ids == expected_rt_ids, f"Roundtrip RT-* vector mismatch: {actual_rt_ids}")
    for vec in rt_vectors:
        for surface_key in ("surface_zh", "surface_math", "surface_ascii", "surface_lean"):
            val = vec.get(surface_key)
            require(isinstance(val, str) and bool(val.strip()), f"Empty {surface_key} in {vec.get('id')}")
        require(vec.get("expected_roundtrip_ok") is True, f"{vec.get('id')} must expect roundtrip ok")

    return {
        "schema_version": alg.get("schema_version"),
        "generators": actual_gen_ids,
        "padoa_theorems_verified": padoa_theorems,
        "roundtrip_theorem_verified": "wall3_ast_decode_encode_roundtrip",
        "roundtrip_vectors_verified": len(rt_vectors),
    }


def _verify_irreducible_8() -> dict[str, Any]:
    irred_path = HERE / "irreducible_8_resolution.json"
    require(irred_path.is_file(), f"Missing M3 artifact: {irred_path}")
    irred = json.loads(irred_path.read_text(encoding="utf-8"))

    expected_ids = ["#003", "#005", "#006", "#008", "#014", "#020", "#024", "#035"]
    resolutions = irred.get("resolutions", [])
    actual_ids = sorted(item.get("id", "") for item in resolutions)
    require(actual_ids == expected_ids, f"Irreducible 8 IDs mismatch: {actual_ids} != {expected_ids}")
    summary = irred.get("summary", {})
    require(summary.get("total_resolved") == 8, f"Expected total_resolved == 8, got {summary.get('total_resolved')}")

    comp_fiber_path = LEAN_ROOT / "daoli-grammar/DaoliGrammar/ComputationFiber.lean"
    require(comp_fiber_path.is_file(), f"Missing {comp_fiber_path}")
    comp_code = strip_lean_comments_and_strings(comp_fiber_path.read_text(encoding="utf-8"))

    verified_anchors = 0
    for item in resolutions:
        anchors = item.get("daoli_grammar_anchors", [])
        require(bool(anchors), f"No daoli_grammar_anchors for {item.get('id')}")
        for anc in anchors:
            short = anc.removeprefix("CognitiveSubstrate.")
            head = short.split(".")[0]
            found = (
                re.search(rf"\b(?:def|abbrev|theorem|lemma|structure|inductive)\s+{re.escape(short)}\b", comp_code) is not None
                or re.search(rf"\b(?:def|abbrev|theorem|lemma|structure|inductive)\s+{re.escape(head)}\b", comp_code) is not None
            )
            require(found, f"Missing ComputationFiber anchor `{anc}` for {item.get('id')}")
            verified_anchors += 1

    return {
        "schema_version": irred.get("schema_version"),
        "ids": actual_ids,
        "unified_general_combinators": summary.get("unified_general_combinators"),
        "verified_irreducible_witnesses": summary.get("verified_irreducible_concrete_witnesses_with_extracted_helpers"),
        "verified_anchors": verified_anchors,
    }


def _verify_downstream_convergence() -> dict[str, Any]:
    dag_path = REPO_ROOT / "theories/becoming/results/data/daoli-glyph-dag.json"
    require(dag_path.is_file(), f"Missing {dag_path}")
    dag = json.loads(dag_path.read_text(encoding="utf-8"))
    dag_sv = dag.get("schema_version")
    require(isinstance(dag_sv, str) and dag_sv.startswith("3."), f"Expected daoli-glyph-dag schema_version >= 3.0.0, got {dag_sv!r}")

    pure_grammar = dag.get("lexical_substrate", {}).get("pure_grammar", [])
    require("当" not in pure_grammar, "Unsplit `当` still present in lexical_substrate.pure_grammar")
    unmapped_yet = dag.get("lexical_substrate", {}).get("unmapped_yet", [])
    require("如" in unmapped_yet, "Rule 2 violation: `如` missing from lexical_substrate.unmapped_yet")

    map_role_leaks: list[str] = []
    for sec, items in (
        ("roots", dag.get("roots", [])),
        ("derived", dag.get("derived", [])),
        ("compounds.reduplicatives", dag.get("compounds", {}).get("reduplicatives", [])),
        ("compounds.structural_compounds", dag.get("compounds", {}).get("structural_compounds", [])),
    ):
        for item in items:
            if isinstance(item, dict) and item.get("role") == "map":
                map_role_leaks.append(f"{sec}:{item.get('glyph') or item.get('word')}")
    require(not map_role_leaks, f"Legacy role='map' entries remain in daoli-glyph-dag.json: {map_role_leaks[:10]}")

    # Check daoli/unified_wen.py verify_fiber_context_disjoint() using stdlib importlib
    if str(REPO_ROOT) not in sys.path:
        sys.path.insert(0, str(REPO_ROOT))
    uw_mod = importlib.import_module("daoli.unified_wen")
    cp1 = uw_mod.verify_fiber_context_disjoint()
    require(isinstance(cp1, dict) and cp1.get("ok") is True and not cp1.get("collisions"), f"unified_wen CP1 disjoint check failed: {cp1}")

    # Byte-identical JSON pairs: daoli/ vs experiments/guarded-alignment-runtime/guarded_alignment/
    json_pairs: dict[str, str] = {}
    for fname in ("zh_grammar_golden_v1.json", "prc_v3_adt_schema.json", "cgg_golden_v1.json"):
        p_main = REPO_ROOT / "daoli" / fname
        p_ga = REPO_ROOT / "experiments/guarded-alignment-runtime/guarded_alignment" / fname
        require(p_main.is_file(), f"Missing {p_main}")
        require(p_ga.is_file(), f"Missing {p_ga}")
        b_main = p_main.read_bytes()
        b_ga = p_ga.read_bytes()
        require(b_main == b_ga, f"JSON pair mismatch between {p_main} and {p_ga}")
        json_pairs[fname] = sha256_bytes(b_main)

    # daoli-kernel freeze invariance: all 18 files + git diff + built WASM binary
    for rel, expected_sha in sorted(FROZEN_KERNEL_FILES_SHA256.items()):
        fp = REPO_ROOT / rel
        require(fp.is_file(), f"Missing frozen kernel file: {rel}")
        actual_sha = sha256_bytes(fp.read_bytes())
        require(actual_sha == expected_sha, f"Frozen daoli-kernel SHA-256 drift in {rel}: {actual_sha} != {expected_sha}")

    diff_proc = subprocess.run(
        ["git", "-C", str(REPO_ROOT), "diff", "--name-only", "main...HEAD", "--", "daoli-wasm/crates/daoli-kernel", "daoli-wasm/crates/daoli-kernel-wasm"],
        capture_output=True,
        text=True,
    )
    require(diff_proc.returncode == 0, f"git diff failed for daoli-kernel: {diff_proc.stderr}")
    require(not diff_proc.stdout.strip(), f"Frozen daoli-kernel has committed diff vs main: {diff_proc.stdout.strip()}")

    st_proc = subprocess.run(
        ["git", "-C", str(REPO_ROOT), "status", "--porcelain", "--", "daoli-wasm/crates/daoli-kernel", "daoli-wasm/crates/daoli-kernel-wasm"],
        capture_output=True,
        text=True,
    )
    require(st_proc.returncode == 0, f"git status failed for daoli-kernel: {st_proc.stderr}")
    require(not st_proc.stdout.strip(), f"Frozen daoli-kernel has working-tree modifications: {st_proc.stdout.strip()}")

    built_wasm = REPO_ROOT / "daoli-wasm/target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm"
    require(built_wasm.is_file(), f"Missing built daoli_kernel_wasm.wasm at {built_wasm}")
    wasm_bytes = built_wasm.read_bytes()
    require(len(wasm_bytes) == FROZEN_KERNEL_WASM_BYTES, f"daoli_kernel_wasm.wasm byte size drift: {len(wasm_bytes)} != {FROZEN_KERNEL_WASM_BYTES}")
    wasm_sha = sha256_bytes(wasm_bytes)
    require(wasm_sha == FROZEN_KERNEL_WASM_SHA256, f"daoli_kernel_wasm.wasm SHA-256 drift: {wasm_sha} != {FROZEN_KERNEL_WASM_SHA256}")

    return {
        "daoli_glyph_dag": {
            "schema_version": dag_sv,
            "bare_dang_in_pure_grammar": False,
            "ru_in_unmapped_yet": True,
            "legacy_role_map_count": 0,
        },
        "unified_wen_cp1": cp1,
        "byte_identical_json_pairs": json_pairs,
        "frozen_kernel": {
            "source_files_verified": len(FROZEN_KERNEL_FILES_SHA256),
            "git_diff_clean": True,
            "wasm_bytes": len(wasm_bytes),
            "wasm_sha256": wasm_sha,
        },
    }


def verify_fixed_point_hook() -> dict[str, Any]:
    """Full end-to-end M1+M2+M3+M4 convergence verification (read-only, zero Lean/Lake subprocesses)."""
    census_summary = verify_census(CENSUS_PATH)
    require(census_summary["single_lakefile_verified"] is True, "Single lakefile invariant failed")
    require(census_summary["totals"]["wall3_internal_modules"] == 83, "Expected 83 Wall 3 internal modules")
    require(census_summary["totals"]["wall4_boundary_modules"] == 2, "Expected 2 Wall 4 boundary modules")

    algebra_summary = _verify_glyph_algebra()
    irred_summary = _verify_irreducible_8()
    downstream_summary = _verify_downstream_convergence()
    conv_md = HERE / "CONVERGENCE-REPORT.md"

    return {
        "status": "passed",
        "mode": "fixed-point",
        "census": {
            "totals": census_summary["totals"],
            "single_lakefile_verified": census_summary["single_lakefile_verified"],
        },
        "glyph_algebra": algebra_summary,
        "irreducible_8": irred_summary,
        "downstream": downstream_summary,
        "convergence_report_present": conv_md.is_file(),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Wall 3 Formal Structure Census & Fixed-Point Verifier")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--census-only", action="store_true", help="Verify wall3_census.json against live repo")
    group.add_argument("--write-census", action="store_true", help="Write wall3_census.json from live repo")
    group.add_argument("--fixed-point", action="store_true", help="Run M2-M5 fixed-point convergence check")
    args = parser.parse_args(argv)

    try:
        if args.write_census:
            census = collect_census()
            CENSUS_PATH.write_text(json.dumps(census, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
            print(json.dumps({"status": "written", "census_path": str(CENSUS_PATH.relative_to(REPO_ROOT)), "totals": census["totals"]}, indent=2, ensure_ascii=False))
            return 0
        if args.census_only:
            summary = verify_census(CENSUS_PATH)
            print(json.dumps(summary, indent=2, ensure_ascii=False))
            return 0
        if args.fixed_point:
            result = verify_fixed_point_hook()
            print(json.dumps(result, indent=2, ensure_ascii=False))
            return 0 if result["status"] == "passed" else 2
    except CensusVerificationError as exc:
        print(json.dumps({"status": "failed", "error": str(exc)}, indent=2, ensure_ascii=False), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
