#!/usr/bin/env python3
"""Hardened `-O`-safe verifier for `CompressionSpillover` (`Row CS1`, L1, 0-axiom Init-only).

Zero bare `assert` statements; every invariant uses `require(...)`.
Enforces without modifying `lakefile.toml`, `periphery-manifest.json`, or any global hotspot:
1. Stateful lexical comment, string, & char-literal stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`, `'...'`).
2. Forbidden-token, Gate 2 unused-binder, Gate 3c (`*firewall*` identifier), and strict import allowlist
   scanner across all 5 `CompressionSpillover*` modules.
3. Unmodified `.olean` compilation under `leanprover/lean4:v4.30.0-rc2` (`-DwarningAsError=true`,
   `LEAN_NUM_THREADS=2`, 0 errors, 0 warnings), building any missing L1 prerequisites from repo
   sources directly into the isolated temporary directory (zero Mathlib, zero `lake` network clone).
4. Full Lean kernel `Environment` audit via `Lean.collectAxioms`, `env.getModuleIdxFor?`,
   transitive `env.header.moduleData` DFS traversal (forbidding `Mathlib`, `OperationalSpace`,
   `UniversalKernel`, `QuantumOperatorLayer`, `UmegakiDPI`, `QuantumMultiBody`,
   `ConstructiveSynthesis`, `Lean` anywhere in the transitive import closure), `Lean.isExtern`,
   `Lean.Compiler.getImplementedBy?`, `isUnsafe`, and `lambdaTelescope` unused-premise checks —
   requiring strictly `[]` (`0` axioms, zero `propext`, zero `Classical.choice`, zero `Quot.sound`)
   across ALL authored declarations AND ALL kernel constants.
5. Frozen-path & global-hotspot integrity check against `main`.
6. Execution of `test_compression_spillover_tampers.py` under `-B -O` unless `--skip-tampers`.
7. `--check-only` and `--static-only` modes.

## Limitations & Failure Walls (Rule 2)
Static scans, Lean kernel compilation, and 0-axiom verification confirm formal syntactic/kernel
validity inside the `PhaseWorld` / `ReserveFormation` / `SpilloverSystem` models only. They never
prove empirical correspondence with deployed neural networks or biological lineages (Rule 2), never
certify eternal safety or permanent irrelevance from finite passing prefixes (`验 ⊭`), and never
derive normative choices from mechanistic dynamics (`独 ⊭`, `ParamIndep.cannot_entail`).
"""
from __future__ import annotations

import argparse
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
REPO_ROOT = LEAN_ROOT.parents[3]
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
PACKAGE = "CompressionSpillover"
RECEIPT_FILE = HERE / "compression-spillover-verification.json"

SCOPE = (
    "Formal Theory (`理 ⊢`) pure 0-axiom (`[]`) Init-only L1 Lean 4 package for Row `CS1` "
    "(`CompressionSpillover`: PrefixAndCapacityObstruction, FiberSpilloverGenesis, FourPhaseRegimes, "
    "EvaluativeBoundaryAndSynthesis, and root barrel). Formalizes finite-prefix separator impossibility, "
    "bounded-capacity pigeonhole FiberSplit, O(1) vs |Code| >= K lower bounds, Core Fiber Spillover "
    "via Kernel.Modal.merged_reads_alike, strict ScopeLt widening beyond EndoRelevantAt, sharp "
    "carrying-margin threshold, shared-latent StandpointInvariant care, truncation-vs-spillover duality, "
    "four-phase scope genesis across a 6-role PhaseWorld, scarcity/stealth/scaling de-generalization walls, "
    "ParamIndep evaluative boundary over SpilloverSystem, and architectural surface re-gating. "
    "Limitations & Failure Walls (Rule 2): empirical correspondence with real neural networks or biological "
    "systems is outside the proof; finite prefixes never certify permanent irrelevance (`验 ⊭`); dynamics "
    "never entail ethical choices (`独 ⊭`); spillover fails under scarcity, stealth extraction, and scaling reversal."
)

MODULES: tuple[tuple[str, str], ...] = (
    ("CompressionSpillover.PrefixAndCapacityObstruction", "CompressionSpillover/PrefixAndCapacityObstruction.lean"),
    ("CompressionSpillover.FiberSpilloverGenesis", "CompressionSpillover/FiberSpilloverGenesis.lean"),
    ("CompressionSpillover.FourPhaseRegimes", "CompressionSpillover/FourPhaseRegimes.lean"),
    ("CompressionSpillover.EvaluativeBoundaryAndSynthesis", "CompressionSpillover/EvaluativeBoundaryAndSynthesis.lean"),
    ("CompressionSpillover", "CompressionSpillover.lean"),
)

ALLOWED_IMPORTS: dict[str, frozenset[str]] = {
    "CompressionSpillover.PrefixAndCapacityObstruction": frozenset({
        "Becoming.Kernel.Modal",
        "Becoming.Kernel.FiniteCounting",
        "Becoming.FinitePrefixFirewall",
        "InfoTheoryClosure.ContextSideInfo",
        "ScopeOrderFormation.EndogenousOrder",
    }),
    "CompressionSpillover.FiberSpilloverGenesis": frozenset({
        "Becoming.Boundaries",
        "Becoming.EvaluativeIndependence",
        "ScopeOrderFormation.WideningAndFirewall",
        "CompressionSpillover.PrefixAndCapacityObstruction",
    }),
    "CompressionSpillover.FourPhaseRegimes": frozenset({
        "Becoming.Kernel.Modal",
        "Becoming.Kernel.FiniteCounting",
        "Becoming.FinitePrefixFirewall",
        "ScopeOrderFormation.EndogenousOrder",
        "CompressionSpillover.PrefixAndCapacityObstruction",
        "CompressionSpillover.FiberSpilloverGenesis",
    }),
    "CompressionSpillover.EvaluativeBoundaryAndSynthesis": frozenset({
        "Becoming.Kernel.Modal",
        "Becoming.Boundaries",
        "Becoming.EvaluativeIndependence",
        "ScopeOrderFormation.EndogenousOrder",
        "ScopeOrderFormation.WideningAndFirewall",
        "CompressionSpillover.PrefixAndCapacityObstruction",
        "CompressionSpillover.FiberSpilloverGenesis",
        "CompressionSpillover.FourPhaseRegimes",
    }),
    "CompressionSpillover": frozenset({
        "CompressionSpillover.PrefixAndCapacityObstruction",
        "CompressionSpillover.FiberSpilloverGenesis",
        "CompressionSpillover.FourPhaseRegimes",
        "CompressionSpillover.EvaluativeBoundaryAndSynthesis",
    }),
}

FORBIDDEN_TRANSITIVE_PREFIXES = (
    "Mathlib",
    "OperationalSpace",
    "UniversalKernel",
    "QuantumOperatorLayer",
    "UmegakiDPI",
    "QuantumMultiBody",
    "ConstructiveSynthesis",
    "Lean",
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
    r"\bprivate\b",
    r"\blemma\b",
    r"\bmacro\b",
    r"\bmacro_rules\b",
    r"\bsyntax\b",
    r"\belab\b",
    r"\brun_cmd\b",
    r"\binitialize\b",
)

FROZEN_OR_HOTSPOT_PATHS = (
    "experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml",
    "experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json",
    "experiments/integrated-correction/general-framework/generative-basis/lean/lean-architecture.json",
    "_process/FOUNDATION-FREEZE-v1.json",
    "papers/CATALOG.json",
    "papers/README.md",
    "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/",
)

EXPECTED_THEOREMS: dict[str, frozenset[str]] = {
    "CompressionSpillover.PrefixAndCapacityObstruction": frozenset({
        "CompressionSpillover.PrefixAndCapacityObstruction.finite_prefix_refutes_exact_oneWay_separator",
        "CompressionSpillover.PrefixAndCapacityObstruction.sound_exclusion_rule_drops_latent_feeder",
        "CompressionSpillover.PrefixAndCapacityObstruction.bounded_capacity_forces_regime_fiberSplit",
        "CompressionSpillover.PrefixAndCapacityObstruction.exact_feeder_tracking_capacity_lower_bound",
        "CompressionSpillover.PrefixAndCapacityObstruction.asymmetry_of_finite_refutation_vs_certification",
    }),
    "CompressionSpillover.FiberSpilloverGenesis": frozenset({
        "CompressionSpillover.FiberSpilloverGenesis.viable_compressed_policy_carries_oneWay_bearer",
        "CompressionSpillover.FiberSpilloverGenesis.viable_compressed_formation_policy_carries_oneWay_bearer",
        "CompressionSpillover.FiberSpilloverGenesis.spillover_strictly_widens_beyond_endogenous_scope",
        "CompressionSpillover.FiberSpilloverGenesis.carrying_margin_necessary_and_sufficient_for_spillover",
        "CompressionSpillover.FiberSpilloverGenesis.carrying_margin_nonvacuity_witness",
        "CompressionSpillover.FiberSpilloverGenesis.shared_latent_induces_standpoint_invariant_care",
        "CompressionSpillover.FiberSpilloverGenesis.dual_truncation_vs_spillover",
    }),
    "CompressionSpillover.FourPhaseRegimes": frozenset({
        "CompressionSpillover.FourPhaseRegimes.niche_isolation_selects_tribeTag_over_selfOnly_and_outperforms_symmetric",
        "CompressionSpillover.FourPhaseRegimes.cross_tag_mixing_kills_tribeTag_and_selfOnly",
        "CompressionSpillover.FourPhaseRegimes.active_parasite_kills_blindAllCare",
        "CompressionSpillover.FourPhaseRegimes.mixed_bounded_regime_uniquely_selects_defendedSymmetric",
        "CompressionSpillover.FourPhaseRegimes.scarcity_wall_refutes_defendedSymmetric",
        "CompressionSpillover.FourPhaseRegimes.stealth_parasite_wall_breaks_defendedSymmetric",
        "CompressionSpillover.FourPhaseRegimes.scaling_reversal_restores_exactFeeder_and_drops_oneWay",
    }),
    "CompressionSpillover.EvaluativeBoundaryAndSynthesis": frozenset({
        "CompressionSpillover.EvaluativeBoundaryAndSynthesis.compression_spillover_admits_evaluative_paramIndep",
        "CompressionSpillover.EvaluativeBoundaryAndSynthesis.re_gating_breaks_shared_latent_standpoint_invariance",
        "CompressionSpillover.EvaluativeBoundaryAndSynthesis.compressionSpilloverSynthesisWitness",
    }),
    "CompressionSpillover": frozenset(),
}

L1_SEARCH_DIRS: tuple[Path, ...] = (
    LEAN_ROOT,
    LEAN_ROOT / "becoming",
    LEAN_ROOT / "deeper",
    LEAN_ROOT / "inquiry-root" / "sufficiency",
    LEAN_ROOT / "inquiry-root",
    LEAN_ROOT / "conditional",
    LEAN_ROOT / "info-theory-closure",
    LEAN_ROOT / "scope-order-formation",
    LEAN_ROOT / "frontier-b",
    LEAN_ROOT / "open-frontier",
    LEAN_ROOT / "concern-emergence",
)

CHAR_LITERAL = re.compile(r"(?<![\w'])'(?:[^'\\\n]|\\(?:x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|[^\n]))'")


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


def scan_source(path: Path, mod_name: str) -> None:
    text = path.read_text(encoding="utf-8")
    code = strip_comments_lexical(text)
    for pat in FORBIDDEN_TOKENS:
        m = re.search(pat, code)
        require(m is None, f"Forbidden token {pat!r} found in {path.name}")
    allowed = ALLOWED_IMPORTS[mod_name]
    for m in re.finditer(r"\bimport\b\s+(?:all\s+)?([A-Za-z0-9_.«»]+)", code):
        imp = m.group(1).replace("«", "").replace("»", "")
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
    # Gate 2: reject `_h...` / `_[A-Za-z]...` binders on theorem signatures if unused or suspicious.
    for header in re.findall(r"\btheorem\s+(.*?)(?::=|\bwhere\b)", code, re.S):
        m_u = re.search(r"[(\{⦃]\s*(?:[^\s:()\[\]{}⦃⦄]+\s+)*(_[A-Za-z][A-Za-z0-9_']*)\b", header)
        if m_u is not None:
            thm_name = header.split()[0] if header.split() else "<unknown>"
            require(
                False,
                f"Gate 2 underscore binder {m_u.group(1)!r} on theorem {thm_name} in {path.name}",
            )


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
        if src is None:  # unreachable guard; kept -O-safe via explicit branch instead of bare assert
            raise RuntimeError(f"Unable to locate L1 prerequisite module {m!r}")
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
    env["LEAN_NUM_THREADS"] = os.environ.get("LEAN_NUM_THREADS", "1")
    env["BECOMING_LEAN_THREADS"] = os.environ.get("BECOMING_LEAN_THREADS", "1")
    env["BECOMING_LEAN_SLOTS"] = os.environ.get("BECOMING_LEAN_SLOTS", "1")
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
        for mod_name, imps in ALLOWED_IMPORTS.items()
        if mod_name != PACKAGE
        for imp in imps
        if not imp.startswith(PACKAGE)
    })
    l1_deps = _topological_l1_deps(direct_l1_roots)

    with tempfile.TemporaryDirectory(prefix="_cs1_olean_", dir=str(HERE)) as td:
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
        audit_driver = tmp_dir / "CS1EnvAudit.lean"
        audit_driver.write_text(
            f"""import Lean.Elab.Command
import Lean.Elab.Term
import Lean.Meta.Basic
import Lean.Util.CollectAxioms
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import CompressionSpillover

open Lean Elab Command Meta in
#eval show CommandElabM Unit from do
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
        IO.println s!"AUDIT_CONST\\t{{modName}}\\t{{kind}}\\t{{name}}\\t{{dr.isSome}}\\t{{isExt}}\\t{{isImpl}}\\t{{isUns}}\\t{{axStr}}"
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
                "file": f"compression-spillover/{rel}",
                "sha256": sha256_file(HERE / rel),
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
            require(len(parts) == 9, f"Malformed AUDIT_CONST line: {line!r}")
            _, mod_name, kind, name, has_dr_str, is_ext_str, is_impl_str, is_uns_str, ax_str = parts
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
            if axs:
                info.setdefault("nonempty_axioms", []).append((kind, name, axs))
            has_dr = has_dr_str == "true"
            if kind in ("ctor", "recursor") or not has_dr:
                info["compiler_helpers"][name] = axs
            elif kind == "theorem":
                info["authored_theorems"][name] = axs
            else:
                info["authored_defs"][name] = axs

        out: dict[str, dict] = {}
        for mod_name, _ in MODULES:
            info = per_mod[mod_name]
            bad_axs = info.get("nonempty_axioms", [])
            require(
                not bad_axs,
                f"Non-empty axioms in {mod_name} (expected strictly []): {bad_axs[:20]}",
            )
            missing = EXPECTED_THEOREMS[mod_name] - set(info["authored_theorems"].keys())
            require(not missing, f"Expected theorems missing from {mod_name}: {sorted(missing)}")
            out[mod_name] = {
                "file": info["file"],
                "sha256": info["sha256"],
                "axiom_policy": info["axiom_policy"],
                "header_imports": sorted(info["header_imports"]),
                "transitive_import_count": len(info["transitive_imports"]),
                "total_env_constants": info["total_env_constants"],
                "authored_theorem_count": len(info["authored_theorems"]),
                "authored_def_and_type_count": len(info["authored_defs"]),
                "compiler_helper_count": len(info["compiler_helpers"]),
                "authored_theorems": dict(sorted(info["authored_theorems"].items())),
                "authored_defs": dict(sorted(info["authored_defs"].items())),
                "authored_union_axioms": [],
                "all_constants_union_axioms": [],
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
    tamper_script = HERE / "test_compression_spillover_tampers.py"
    require(tamper_script.exists(), f"Missing tamper suite {tamper_script}")
    env = dict(os.environ)
    if force_static_only:
        env["EXACT_LEAN"] = "0"
    else:
        env.pop("EXACT_LEAN", None)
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
    ap.add_argument("--skip-tampers", action="store_true", help="Skip tamper execution")
    ap.add_argument("--check-only", action="store_true", help="Verify against committed receipt without rewriting UTC")
    ap.add_argument("--static-only", action="store_true", help="Run lexical/import scans + tampers without Lean compilation")
    args = ap.parse_args()

    check_frozen_and_hotspots_untouched()
    for mod_name, rel_src in MODULES:
        src_path = HERE / rel_src
        require(src_path.exists(), f"Missing module source {src_path}")
        scan_source(src_path, mod_name)

    if args.static_only or os.environ.get("EXACT_LEAN") == "0":
        tampers_ok = False if args.skip_tampers else run_tampers(force_static_only=True)
        print(json.dumps({
            "mode": "static-only",
            "status": "passed",
            "python_optimize": not __debug__,
            "tampers_checked": tampers_ok,
            "scope_len": len(SCOPE),
            "exact_lean": 0,
        }, ensure_ascii=False, indent=2))
        return 0

    modules_audit = build_and_audit_all()
    tampers_ok = False if args.skip_tampers else run_tampers()

    source_paths = {m: f"compression-spillover/{rel}" for m, rel in MODULES}
    source_sha256 = {m: modules_audit[m]["sha256"] for m, _ in MODULES}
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
        "row": "CS1",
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
    RECEIPT_FILE.write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "mode": "write-receipt",
        "status": receipt["status"],
        "python_optimize": receipt["python_optimize"],
        "tampers_checked": receipt["tampers_checked"],
        "authored_theorems": total_theorems,
        "authored_declarations": total_decls,
        "total_env_constants": total_consts,
        "authored_axioms": [],
        "receipt": str(RECEIPT_FILE),
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
