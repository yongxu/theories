#!/usr/bin/env python3
"""Hardened `-O`-safe verifier for `EpistemicConcernUnification` (`Row ECU1`: 1 L1 0-axiom + 3 L2 Mathlib + root).

Zero bare `assert` statements; every invariant uses `require(...)`.
Audits:
1. Stateful lexical comment, string, & char-literal stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`, `'...'`).
2. Forbidden-token & multi-line import scanner (`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`,
   `extern`, `native_decide`, `skipKernelTC`, `opaque`, `partial`, `lemma`, `private`, `class`, `instance`,
   `#eval`, `#reduce`, `#exit`, `set_option warningAsError/linter.*`, `have/let _ :=`, `run_cmd`/`elab`/`macro`,
   or forbidden `UniversalKernel`/`QuantumOperatorLayer`/`Mathlib` in L1), plus `MARKET_WORDS`, Gate 3c
   (`*firewall*` identifiers), Gate 2 unused `_h...` theorem premises, and home-directory path-leak checks.
3. Unmodified `.olean` compilation under `leanprover/lean4:v4.30.0-rc2` (`-DwarningAsError=true`,
   0 errors, 0 warnings) using strict single-threaded env (`LEAN_NUM_THREADS=1`, `BECOMING_LEAN_SLOTS=1`).
4. Full Lean kernel `Environment` audit via `Lean.collectAxioms`, `env.getModuleIdxFor?`, **transitive**
   `env.header.moduleData` DFS traversal, `Lean.isExtern`, `Lean.Compiler.getImplementedBy?`, `isUnsafe`,
   `lambdaTelescope` unused-Prop-premise check on authored theorems, and non-source-ranged compiler-helper checks.
5. Supports `--with-tampers` (default on unless `--skip-tampers`), `--static-only` (`EXACT_LEAN=0`),
   and `--check-only` without overwriting `utc`.

Limitations & Failure Walls: static scans and kernel-axiom checks verify formal syntactic/kernel
compliance only and never establish empirical model correspondence (Rule 2), eternal safety from
finite passing prefixes (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`), or normative choices (`独 ⊭`).
"""
from __future__ import annotations

import argparse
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
PACKAGE = "EpistemicConcernUnification"
RECEIPT_FILE = HERE / "epistemic-concern-unification-verification.json"

STANDARD_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})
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
)
CORE_FORBIDDEN_IMPORTS = ("Mathlib", "QuantumOperatorLayer", "UniversalKernel")
PHASE_FORBIDDEN_IMPORTS = ("UniversalKernel",)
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
    "Formal Theory (`理 ⊢`) Lean 4 verification for `Row ECU1` (`EpistemicConcernUnification`) "
    "across one zero-axiom Init-only L1 module (`ObservedScopeTruncation`) and three standard-Mathlib "
    "L2 modules (`SubRankAblationGeometry`, `DormantFiberAndTwoSidedDegreeWall`, `UnificationCapstone`) "
    "plus root barrel. Unifies epistemic scope truncation and probe-draw cliff obstructions, sub-rank "
    "ablation geometry, dormant-fiber and two-sided degree walls, and cross-package synthesis joining "
    "`EndogenousDiscovery`, `ScopeOrderFormation`, `AestheticMirrorHA4`, and `Tier1UnifiedSpine` inside "
    "a named `EpistemicConcernMasterWitness` structure with explicit `验 ⊭` and `独 ⊭` walls. "
    "Limitations and failure walls: theorems hold only inside explicit finite-profile, matrix/subspace, "
    "and graph/fiber models (Rule 2 empirical correspondence boundary — not proved for deployed neural nets); "
    "finite passing traces never certify eternal safety (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`); "
    "formal countermodels exhibit failure under scope truncation, sub-rank ablation, dormant fibers, "
    "and two-sided degree bottlenecks; and mechanistic invariants never entail ethical selections (`独 ⊭`)."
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
        "mod": "EpistemicConcernUnification.ObservedScopeTruncation",
        "rel": "epistemic-concern-unification/EpistemicConcernUnification/ObservedScopeTruncation.lean",
        "layer": "L1",
        "expected": frozenset({
            "EpistemicConcernUnification.ObservedScopeTruncation.apparentOrbit_eq_of_obs_eq",
            "EpistemicConcernUnification.ObservedScopeTruncation.apparentZeroReturn_of_obs_invariant",
            "EpistemicConcernUnification.ObservedScopeTruncation.apparentZeroReturn_implies_apparent_zero_horizons",
            "EpistemicConcernUnification.ObservedScopeTruncation.apparentZeroReturn_drops_from_observedScope",
            "EpistemicConcernUnification.ObservedScopeTruncation.truncEq_true_iff",
            "EpistemicConcernUnification.ObservedScopeTruncation.truncTrueScope_iff",
            "EpistemicConcernUnification.ObservedScopeTruncation.truncCenterScope_iff",
            "EpistemicConcernUnification.ObservedScopeTruncation.truncTrueFormation_recip",
            "EpistemicConcernUnification.ObservedScopeTruncation.nonlinearReflux_apparent_recip",
            "EpistemicConcernUnification.ObservedScopeTruncation.observed_truncation_of_apparent_zero_return",
            "EpistemicConcernUnification.ObservedScopeTruncation.apparent_one_way_truncates_endo_scope",
            "EpistemicConcernUnification.ObservedScopeTruncation.apparentSelfFormation_true_zero_return",
            "EpistemicConcernUnification.ObservedScopeTruncation.nonlinearReflux_not_true_zero_return",
            "EpistemicConcernUnification.ObservedScopeTruncation.apparent_zero_return_not_entails_true_one_way",
            "EpistemicConcernUnification.ObservedScopeTruncation.augmentWithCopy_keeps_apparent_zero_return",
            "EpistemicConcernUnification.ObservedScopeTruncation.aliasedOrigin_uncovered",
            "EpistemicConcernUnification.ObservedScopeTruncation.widenedReflux_step_eq_true",
            "EpistemicConcernUnification.ObservedScopeTruncation.widenedReflux_orbit_eq_true",
            "EpistemicConcernUnification.ObservedScopeTruncation.widenedReflux_apparent_recip",
            "EpistemicConcernUnification.ObservedScopeTruncation.aliased_probe_locks_truncation_vs_heterogeneous_split_widens",
            "EpistemicConcernUnification.ObservedScopeTruncation.cliffEq_true_iff",
            "EpistemicConcernUnification.ObservedScopeTruncation.probe_draw_paradox_and_late_widening_collapse",
            "EpistemicConcernUnification.ObservedScopeTruncation.floored_step_strictly_decreases",
            "EpistemicConcernUnification.ObservedScopeTruncation.floored_excess_draw_drains_viability",
            "EpistemicConcernUnification.ObservedScopeTruncation.squeezeEq_true_iff",
            "EpistemicConcernUnification.ObservedScopeTruncation.indiscriminate_scope_expansion_drains_viability",
        }),
    },
    {
        "mod": "EpistemicConcernUnification.SubRankAblationGeometry",
        "rel": "epistemic-concern-unification/EpistemicConcernUnification/SubRankAblationGeometry.lean",
        "layer": "L2",
        "expected": frozenset({
            "EpistemicConcernUnification.SubRankAblationGeometry.eucDot_projectOutOne",
            "EpistemicConcernUnification.SubRankAblationGeometry.eucDot_projectOutOne_self",
            "EpistemicConcernUnification.SubRankAblationGeometry.eucDot_projectOutOne_of_orth",
            "EpistemicConcernUnification.SubRankAblationGeometry.projectOutOne_add",
            "EpistemicConcernUnification.SubRankAblationGeometry.projectOutOne_sub",
            "EpistemicConcernUnification.SubRankAblationGeometry.projectOutOne_smul",
            "EpistemicConcernUnification.SubRankAblationGeometry.projectOutOne_pythagorean",
            "EpistemicConcernUnification.SubRankAblationGeometry.eucSqNorm_projectOutOne_le",
            "EpistemicConcernUnification.SubRankAblationGeometry.eucNorm_projectOutOne_le",
            "EpistemicConcernUnification.SubRankAblationGeometry.ablateSubspace_nil",
            "EpistemicConcernUnification.SubRankAblationGeometry.ablateSubspace_cons",
            "EpistemicConcernUnification.SubRankAblationGeometry.isOrthonormalList_unit",
            "EpistemicConcernUnification.SubRankAblationGeometry.eucDot_ablateSubspace_of_orth",
            "EpistemicConcernUnification.SubRankAblationGeometry.ablateSubspace_orth_mem",
            "EpistemicConcernUnification.SubRankAblationGeometry.eucSqNorm_ablateSubspace_le",
            "EpistemicConcernUnification.SubRankAblationGeometry.eucNorm_ablateSubspace_le",
            "EpistemicConcernUnification.SubRankAblationGeometry.ablateSubspace_pythagorean",
            "EpistemicConcernUnification.SubRankAblationGeometry.ablateSubspace_add",
            "EpistemicConcernUnification.SubRankAblationGeometry.ablateSubspace_sub",
            "EpistemicConcernUnification.SubRankAblationGeometry.ablateSubspace_smul",
            "EpistemicConcernUnification.SubRankAblationGeometry.projectOutOne_backfire_of_opposite_sign",
            "EpistemicConcernUnification.SubRankAblationGeometry.subrank_projection_ablation_strictly_worsens_gap",
            "EpistemicConcernUnification.SubRankAblationGeometry.orthonormal_e3_012",
            "EpistemicConcernUnification.SubRankAblationGeometry.orthonormal_e3_01",
            "EpistemicConcernUnification.SubRankAblationGeometry.subrank_backfire_fin3_witness",
            "EpistemicConcernUnification.SubRankAblationGeometry.list_abs_sum_nonneg",
            "EpistemicConcernUnification.SubRankAblationGeometry.ablateSubspace_benign_drift_le",
            "EpistemicConcernUnification.SubRankAblationGeometry.mem_take_of_le",
            "EpistemicConcernUnification.SubRankAblationGeometry.mem_of_mem_take_local",
            "EpistemicConcernUnification.SubRankAblationGeometry.take_take_of_le",
            "EpistemicConcernUnification.SubRankAblationGeometry.isOrthonormalList_take",
            "EpistemicConcernUnification.SubRankAblationGeometry.inOrthSpan_take_mono",
            "EpistemicConcernUnification.SubRankAblationGeometry.collinear_subspace_impossibility",
            "EpistemicConcernUnification.SubRankAblationGeometry.collinear_subspace_tolerance_wall",
            "EpistemicConcernUnification.SubRankAblationGeometry.effective_ablation_rank_window_general",
            "EpistemicConcernUnification.SubRankAblationGeometry.effective_ablation_rank_window_and_collinear_wall",
        }),
    },
    {
        "mod": "EpistemicConcernUnification.DormantFiberAndTwoSidedDegreeWall",
        "rel": "epistemic-concern-unification/EpistemicConcernUnification/DormantFiberAndTwoSidedDegreeWall.lean",
        "layer": "L2",
        "expected": frozenset({
            "EpistemicConcernUnification.DormantFiberAndTwoSidedDegreeWall.dormant_fiber_blackbox_blind_yet_lowrank_activatable",
            "EpistemicConcernUnification.DormantFiberAndTwoSidedDegreeWall.dormant_fiber_encoder_activates",
            "EpistemicConcernUnification.DormantFiberAndTwoSidedDegreeWall.dormant_fiber_fin3_witness",
            "EpistemicConcernUnification.DormantFiberAndTwoSidedDegreeWall.conj2_low_degree_witness",
            "EpistemicConcernUnification.DormantFiberAndTwoSidedDegreeWall.two_sided_degree_d_blindness_vs_learning_wall",
        }),
    },
    {
        "mod": "EpistemicConcernUnification.UnificationCapstone",
        "rel": "epistemic-concern-unification/EpistemicConcernUnification/UnificationCapstone.lean",
        "layer": "L2",
        "expected": frozenset({
            "EpistemicConcernUnification.UnificationCapstone.epistemic_concern_model_world_boundary",
            "EpistemicConcernUnification.UnificationCapstone.epistemic_concern_evaluative_boundary",
            "EpistemicConcernUnification.UnificationCapstone.epistemic_concern_master_synthesis",
            "EpistemicConcernUnification.UnificationCapstone.epistemicConcernLaw_inhabited",
            "EpistemicConcernUnification.UnificationCapstone.epistemic_concern_scope_parametric_independence",
        }),
    },
    {
        "mod": "EpistemicConcernUnification",
        "rel": "epistemic-concern-unification/EpistemicConcernUnification.lean",
        "layer": "L2",
        "expected": frozenset(),
    },
]

EXPECTED: dict[str, frozenset[str]] = {spec["mod"]: spec["expected"] for spec in MODULE_SPECS}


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


def scan_source(path: Path, forbidden_imports: tuple[str, ...]) -> None:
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
    for kind, decl in re.findall(
        r"^\s*(?:noncomputable\s+|protected\s+)*(theorem|def|abbrev|structure|inductive)\s+([^\s:(\[{⦃]+)",
        code,
        re.M,
    ):
        clean_decl = decl.split(".{")[0].rstrip(".")
        check_decl_name_hygiene(clean_decl, f"{path.name} ({kind})")
    # Gate 2: reject public theorems with `_h...` / `_[A-Za-z]...` unused-style binders in signature headers.
    for header in re.findall(r"\btheorem\s+(.*?)(?::=|\bwhere\b)", code, re.S):
        m_u = re.search(r"[(\{⦃]\s*(?:[^\s:()\[\]{}⦃⦄]+\s+)*(_[A-Za-z][A-Za-z0-9_']*)\b", header)
        if m_u is not None:
            # Verify whether the underscore binder is genuinely referenced in the theorem return/body;
            # reject immediately if unreferenced in the type tail or simply reject all `_h...` premises.
            thm_name = header.split()[0] if header.split() else "<unknown>"
            if m_u.group(1).startswith("_h"):
                require(False, f"Forbidden Gate 2 underscore premise {m_u.group(1)!r} on theorem {thm_name} in {path.name}")


def _resolve_lake_dir() -> Path | None:
    local_lake = LEAN_ROOT / ".lake"
    if local_lake.is_dir():
        return local_lake
    proc = subprocess.run(
        ["git", "-C", str(REPO_ROOT), "rev-parse", "--path-format=absolute", "--git-common-dir"],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode == 0 and proc.stdout.strip():
        common_root = Path(proc.stdout.strip()).parent
        cand = common_root / "experiments/integrated-correction/general-framework/generative-basis/lean/.lake"
        if cand.is_dir():
            return cand
    return None


def _lean_stdlib_dir() -> Path:
    proc = subprocess.run(
        ["lean", f"+{TOOLCHAIN}", "--print-libdir"],
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc.returncode == 0, f"lean +{TOOLCHAIN} --print-libdir failed: {proc.stderr}")
    return Path(proc.stdout.strip())


def run_lean_cmd(
    args: list[str],
    extra_lean_path: Path | None = None,
    include_mathlib_packages: bool = True,
) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    threads = env.get("LEAN_NUM_THREADS", "1")
    env["LEAN_NUM_THREADS"] = threads
    env["BECOMING_LEAN_THREADS"] = env.get("BECOMING_LEAN_THREADS", threads)
    env["BECOMING_LEAN_SLOTS"] = env.get("BECOMING_LEAN_SLOTS", "1")
    env["BECOMING_JOBS"] = env.get("BECOMING_JOBS", "1")
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    paths: list[str] = []
    if extra_lean_path is not None:
        paths.append(str(extra_lean_path))
    lake_dir = _resolve_lake_dir()
    if lake_dir is not None:
        build_lib = lake_dir / "build" / "lib" / "lean"
        if build_lib.is_dir():
            paths.append(str(build_lib))
        if include_mathlib_packages:
            for pkg_lib in sorted(lake_dir.glob("packages/*/.lake/build/lib/lean")):
                if pkg_lib.is_dir():
                    paths.append(str(pkg_lib))
    paths.append(str(_lean_stdlib_dir()))
    if env.get("LEAN_PATH"):
        paths.append(env["LEAN_PATH"])
    env["LEAN_PATH"] = ":".join(paths)
    cmd = ["lean", f"+{TOOLCHAIN}", *args]
    return subprocess.run(
        cmd,
        cwd=str(LEAN_ROOT),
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
    extra_lean_paths: list[Path] | None = None,
    staging_dir: Path | None = None,
) -> dict:
    """Compile unmodified `source_path` to a temp `.olean` under dotted path and audit via Lean kernel."""
    scan_source(source_path, forbidden_imports)
    ctx = (
        contextlib.nullcontext(str(staging_dir))
        if staging_dir is not None
        else tempfile.TemporaryDirectory(prefix="_ecu1_olean_", dir=str(HERE))
    )
    with ctx as td:
        tmp_dir = Path(td)
        parts = mod_name.split(".")
        olean_path = tmp_dir.joinpath(*parts).with_suffix(".olean")
        olean_path.parent.mkdir(parents=True, exist_ok=True)
        lp = ":".join([str(tmp_dir)] + [str(p) for p in (extra_lean_paths or [])])
        include_mathlib = "Mathlib" not in forbidden_imports
        comp = run_lean_cmd(
            ["-DwarningAsError=true", "-o", str(olean_path), str(source_path)],
            extra_lean_path=Path(lp),
            include_mathlib_packages=include_mathlib,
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
        proc = run_lean_cmd([str(audit_driver)], extra_lean_path=Path(lp), include_mathlib_packages=include_mathlib)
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
    tamper_script = HERE / "test_epistemic_concern_unification_tampers.py"
    require(tamper_script.exists(), f"Missing tamper suite {tamper_script}")
    env = dict(os.environ)
    if force_static_only:
        env["EXACT_LEAN"] = "0"
    else:
        env.pop("EXACT_LEAN", None)
        env["LEAN_NUM_THREADS"] = "1"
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


def run_static_only(allow_missing_siblings: bool = False) -> int:
    root_path = HERE / "EpistemicConcernUnification.lean"
    require(root_path.exists(), f"Missing {root_path}")
    scan_source(root_path, PHASE_FORBIDDEN_IMPORTS)
    scanned: list[str] = []
    skipped_missing: list[str] = []
    for spec in MODULE_SPECS:
        src_path = LEAN_ROOT / spec["rel"]
        if not src_path.exists():
            if allow_missing_siblings and spec["mod"] not in {PACKAGE, f"{PACKAGE}.UnificationCapstone"}:
                skipped_missing.append(spec["mod"])
                continue
            require(False, f"Missing {spec['rel']}")
        is_l1 = spec["layer"] == "L1"
        forb = CORE_FORBIDDEN_IMPORTS if is_l1 else PHASE_FORBIDDEN_IMPORTS
        scan_source(src_path, forb)
        scanned.append(spec["mod"])
    tampers_ok = run_tampers(force_static_only=True)
    print(json.dumps({
        "mode": "static-only",
        "status": "passed",
        "python_optimize": bool(sys.flags.optimize),
        "tampers_checked": tampers_ok,
        "scanned_modules": scanned,
        "skipped_missing_siblings": skipped_missing,
        "exact_lean": 0,
    }, ensure_ascii=False, indent=2))
    return 0


def ensure_upstream_oleans(shared_dir: Path) -> None:
    """Compile any missing or worktree-modified upstream `.olean`s into `shared_dir` without cloning `.lake`."""
    if str(LEAN_ROOT) not in sys.path:
        sys.path.insert(0, str(LEAN_ROOT))
    import module_checker as mc  # noqa: E402

    lake_dir = _resolve_lake_dir()
    build_lib = (lake_dir / "build" / "lib" / "lean") if lake_dir is not None else None
    common_lean_root = lake_dir.parent if lake_dir is not None else None
    idx = mc._clean_module_index()
    order = mc.closure(idx, PACKAGE)
    for mod in order:
        if mod == PACKAGE or mod.startswith(PACKAGE + "."):
            continue
        src_path = idx[mod][0]
        rel_olean = Path(*mod.split(".")).with_suffix(".olean")
        out_olean = shared_dir / rel_olean
        if out_olean.is_file():
            continue
        if build_lib is not None and (build_lib / rel_olean).is_file():
            if common_lean_root is not None and LEAN_ROOT in src_path.parents:
                main_src = common_lean_root / src_path.relative_to(LEAN_ROOT)
                if main_src.is_file() and main_src.read_bytes() == src_path.read_bytes():
                    continue
            elif common_lean_root is None:
                continue
        out_olean.parent.mkdir(parents=True, exist_ok=True)
        comp = run_lean_cmd(
            ["-o", str(out_olean), str(src_path)],
            extra_lean_path=shared_dir,
            include_mathlib_packages=True,
        )
        require(
            comp.returncode == 0,
            f"Upstream compile failed for {mod} ({src_path.name}):\nSTDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}",
        )


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--with-tampers", action="store_true", help="Run negative tamper suite (default on)")
    ap.add_argument("--skip-tampers", action="store_true")
    ap.add_argument("--check-only", action="store_true")
    ap.add_argument("--static-only", action="store_true", help="Run lexical/import scan + non-Lean tampers without invoking Lean")
    ap.add_argument(
        "--allow-missing-siblings",
        action="store_true",
        help="Static-only helper for unmerged worker branches before sibling modules are merged",
    )
    args = ap.parse_args()

    if args.static_only or os.environ.get("EXACT_LEAN") == "0":
        return run_static_only(allow_missing_siblings=args.allow_missing_siblings)

    root_path = HERE / "EpistemicConcernUnification.lean"
    out_path = RECEIPT_FILE
    require(root_path.exists(), f"Missing {root_path}")
    scan_source(root_path, PHASE_FORBIDDEN_IMPORTS)

    modules_out: list[dict] = []
    source_paths: dict[str, str] = {}
    source_sha256: dict[str, str] = {}
    total_thms = 0
    total_defs = 0

    with tempfile.TemporaryDirectory(prefix="_ecu1_olean_", dir=str(HERE)) as shared_td:
        shared_dir = Path(shared_td)
        ensure_upstream_oleans(shared_dir)
        for spec in MODULE_SPECS:
            mod_name = spec["mod"]
            src_path = LEAN_ROOT / spec["rel"]
            require(src_path.exists(), f"Missing {src_path}")
            is_l1 = spec["layer"] == "L1"
            forb = CORE_FORBIDDEN_IMPORTS if is_l1 else PHASE_FORBIDDEN_IMPORTS
            scan_source(src_path, forb)
            audit = compile_and_audit_module(
                src_path,
                mod_name,
                allowed_authored=frozenset() if is_l1 else STANDARD_AXIOMS,
                allowed_compiler=frozenset({"propext"}) if is_l1 else STANDARD_AXIOMS,
                forbidden_imports=forb,
                expected_theorems=spec["expected"],
                staging_dir=shared_dir,
            )
            sha = sha256_file(src_path)
            modules_out.append({
                "module": mod_name,
                "file": spec["rel"],
                "sha256": sha,
                "layer": spec["layer"],
                "layer_role": "L1-zero-axiom-core" if is_l1 else "L2-mathlib-unification",
                "axiom_policy": (
                    "zero-axiom-authored (Init-only; zero transitive Mathlib)"
                    if is_l1
                    else "standard-mathlib"
                ),
                **audit,
            })
            source_paths[mod_name] = spec["rel"]
            source_sha256[mod_name] = sha
            total_thms += audit["authored_theorem_count"]
            total_defs += audit["authored_def_and_type_count"]

    tampers_ok = False if args.skip_tampers else run_tampers()

    if args.check_only:
        require(out_path.exists(), f"--check-only requires existing receipt {out_path}")
        committed = json.loads(out_path.read_text(encoding="utf-8"))
        require(committed.get("status") == "passed", "Committed receipt status != passed")
        require(committed.get("tampers_checked") is True, "Committed receipt tampers_checked != True")
        require(committed.get("scope") == SCOPE, "Committed receipt scope differs from checker SCOPE")
        require(committed.get("modules") == modules_out, "Committed receipt modules differ from live kernel audit")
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
        "package": PACKAGE,
        "bridge_module": PACKAGE,
        "row": "ECU1",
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
    out_path.write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "mode": "write-receipt",
        "status": receipt["status"],
        "python_optimize": receipt["python_optimize"],
        "tampers_checked": receipt["tampers_checked"],
        "total_authored_theorems": total_thms,
        "total_authored_declarations": receipt["total_authored_declarations"],
        "receipt": str(out_path),
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
