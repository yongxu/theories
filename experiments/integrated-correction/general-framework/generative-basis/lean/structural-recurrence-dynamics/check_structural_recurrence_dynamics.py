#!/usr/bin/env python3
"""Hardened `-O`-safe verifier for `StructuralRecurrenceDynamics` (`Row SR3-L2`, Mathlib L2).

Zero bare `assert` statements; every invariant uses `require(...)`.
Supports:
- `--static-only`: `EXACT_LEAN=0` static/hygiene/anti-drift audit (AI-written header, forbidden
  tokens, stale `OperationalSpace.DonskerVaradhan` import ban, market words, path-leak check,
  root barrel import-only check, and expected theorem declarations).
- `--lib PATH`: explicit extra `.olean` search path (repeatable) so the package can be verified
  against local/sibling `.olean` builds before 3-way `lakefile.toml` registration at `HC1`.
- `--with-tampers` / `--skip-tampers`: run `test_structural_recurrence_dynamics_tampers.py`.
- `--check-only`: validate existing `structural-recurrence-dynamics-verification.json` without
  overwriting `utc`.

Limitations & Failure Walls (Rule 2): formal checks establish syntactic/kernel compliance within
the explicit `OperationalSpace.Willems`, `ProbabilityCore.DonskerVaradhan`, and
`GenerativeViability.ContinuousFEPBridge` models only; they never prove empirical parameter
correspondence, eternal safety from finite prefixes (`NEVER_CERTIFIED_BY_FINITE_LOGS` / `验 ⊭`),
or normative selections from dynamics (`独 ⊭`).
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
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
REPO_ROOT = LEAN_ROOT.parents[4]
PACKAGE = "StructuralRecurrenceDynamics"
RECEIPT_FILE = HERE / "structural-recurrence-dynamics-verification.json"
TOOLCHAIN_FILE = LEAN_ROOT / "lean-toolchain"
TOOLCHAIN = (
    TOOLCHAIN_FILE.read_text(encoding="utf-8").strip()
    if TOOLCHAIN_FILE.is_file()
    else "leanprover/lean4:v4.30.0-rc2"
)
PATH_LEAK = "/" + "Users" + "/"

STANDARD_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})
FORBIDDEN_TOKENS = (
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
)
FORBIDDEN_IMPORTS = (
    "OperationalSpace.DonskerVaradhan",
    "QuantumOperatorLayer",
    "UniversalKernel",
)
MARKET_WORDS = frozenset({
    "cost", "costs", "costly", "costing", "charge", "charges", "charged", "charging",
    "budget", "budgets", "budgeted", "pay", "pays", "paying", "payment", "payments", "paid",
    "price", "prices", "priced", "pricing", "spend", "spends", "spending", "spent",
    "accounting", "credit", "credits", "credited", "crediting", "fee", "fees",
    "profit", "profits", "profitable", "fund", "funds", "funded", "funding",
})

SCOPE = (
    "StructuralRecurrenceDynamics (Row SR3-L2, standard-Mathlib L2 quantitative companion to "
    "0-axiom StructuralRecurrence): joins StructuralRecurrence.Core (ClassUnceasing) onto "
    "OperationalSpace.Willems (realReserveComp, realDrawdownComp, targetGapComp, "
    "bilateral_draw_renewal_phase_transition via run_dissipation_telescope + Archimedean Nat.ceil, "
    "exponential_headroom_recovery via storage_exp_decay_run, and "
    "cyclic_plural_renewal_small_gain_phase_transition via nNode_small_gain_certifies_kernel vs "
    "small_gain_gt_one_escapes_parametric) and joins ProbabilityCore.DonskerVaradhan + "
    "GenerativeViability.ContinuousFEPBridge (riskSensitive_margin_chain, "
    "kl_shifted_drawdown_bound via dv_gap_eq_kl, theta_regime_split_mean_safe_tail_collapse with "
    "concrete Bool witness theta_regime_split_bool_witness, and "
    "riskSensitive_atTop_recovers_l1_totalBurden via dv_atTop_min_act_recovers_totalBurden). "
    "Limitations and failure walls: empirical parameter correspondence on biological, neural, or "
    "institutional substrates is outside the formalism (Rule 2 correspondence boundary); finite "
    "passing traces never certify eternal recurrence (NEVER_CERTIFIED_BY_FINITE_LOGS / 验 ⊭); "
    "and dynamical invariants never entail normative obligations (独 ⊭)."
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
        "mod": "StructuralRecurrenceDynamics.ReservePhaseTransition",
        "rel": "structural-recurrence-dynamics/StructuralRecurrenceDynamics/ReservePhaseTransition.lean",
        "expected": frozenset({
            "StructuralRecurrenceDynamics.viable_reserve_phase",
            "StructuralRecurrenceDynamics.drawdown_deficit_breach_phase",
            "StructuralRecurrenceDynamics.bilateral_draw_renewal_phase_transition",
            "StructuralRecurrenceDynamics.exponential_headroom_recovery",
            "StructuralRecurrenceDynamics.exponential_headroom_recovery_witness",
            "StructuralRecurrenceDynamics.cyclic_plural_renewal_small_gain_phase_transition",
            "StructuralRecurrenceDynamics.cyclic_plural_renewal_small_gain_concrete_witness",
        }),
    },
    {
        "mod": "StructuralRecurrenceDynamics.RiskSensitiveRecurrence",
        "rel": "structural-recurrence-dynamics/StructuralRecurrenceDynamics/RiskSensitiveRecurrence.lean",
        "expected": frozenset({
            "StructuralRecurrenceDynamics.riskSensitive_margin_chain",
            "StructuralRecurrenceDynamics.kl_shifted_drawdown_bound",
            "StructuralRecurrenceDynamics.theta_regime_split_mean_safe_tail_collapse",
            "StructuralRecurrenceDynamics.theta_regime_split_bool_witness",
            "StructuralRecurrenceDynamics.riskSensitive_atTop_recovers_l1_totalBurden",
        }),
    },
    {
        "mod": "StructuralRecurrenceDynamics",
        "rel": "structural-recurrence-dynamics/StructuralRecurrenceDynamics.lean",
        "expected": frozenset(),
    },
]

DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(theorem|lemma|def|abbrev|inductive|structure)\s+([^\s:(\[{⦃]+)"
)
SCOPE_OPEN_RE = re.compile(r"^\s*(?:noncomputable\s+)?(namespace|section)\b\s*([A-Za-z0-9_.«»]*)")
SCOPE_END_RE = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_.«»]+))?\s*$")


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
    return "".join(out)


def name_words(full: str) -> list[str]:
    return [
        w.lower()
        for part in re.split(r"[._']", full)
        for w in re.findall(r"[A-Z]?[a-z]+|[A-Z]+(?![a-z])|[0-9]+", part)
    ]


def scan_source(
    path: Path,
    forbidden_imports: tuple[str, ...] = FORBIDDEN_IMPORTS,
    expected_theorems: frozenset[str] = frozenset(),
    expect_import_only: bool = False,
) -> dict:
    text = path.read_text(encoding="utf-8")
    require("AI-written" in text[:1500], f"{path.name}: missing AI-written provenance header in first 1500 chars")
    require(PATH_LEAK not in text, f"{path.name}: absolute home-directory path leak")

    code = strip_comments_lexical(text)
    for pat in FORBIDDEN_TOKENS:
        m = re.search(pat, code)
        require(m is None, f"Forbidden token {pat!r} found in {path.name}")

    header_imports: list[str] = []
    for m in re.finditer(r"\bimport\b\s+(?:all\s+)?([A-Za-z0-9_.«»]+)", code):
        mod = m.group(1)
        header_imports.append(mod)
        for bad in forbidden_imports:
            require(
                not (mod == bad or mod.startswith(bad + ".")),
                f"Forbidden import {mod!r} in {path.name}",
            )

    scope_stack: list[tuple[str, str]] = []
    authored_theorems: list[str] = []
    authored_defs: list[str] = []
    for line in code.splitlines():
        sc = SCOPE_OPEN_RE.match(line)
        if sc:
            scope_stack.append((sc.group(1), sc.group(2)))
            continue
        em = SCOPE_END_RE.match(line)
        if em and scope_stack:
            scope_stack.pop()
            continue
        dm = DECL_RE.match(line)
        if dm:
            kind, short = dm.group(1), dm.group(2).split(".{")[0].rstrip(".")
            if short.startswith("_root_."):
                full = short[len("_root_."):]
            else:
                ns_parts = [nm for sk, nm in scope_stack if sk == "namespace" and nm]
                full = ".".join([*ns_parts, short]) if ns_parts else short
            bad_words = sorted(set(name_words(full)) & MARKET_WORDS)
            require(not bad_words, f"Forbidden market words {bad_words} in declaration {full} ({path.name})")
            require("firewall" not in short.lower(), f"Forbidden firewall boilerplate name {full} ({path.name})")
            if kind in ("theorem", "lemma"):
                authored_theorems.append(full)
            else:
                authored_defs.append(full)

    if expect_import_only:
        require(
            not authored_theorems and not authored_defs,
            f"Root barrel {path.name} must contain imports only, found {authored_theorems + authored_defs}",
        )

    missing = expected_theorems - set(authored_theorems)
    require(not missing, f"Expected theorems missing from {path.name}: {sorted(missing)}")

    return {
        "header_imports": sorted(header_imports),
        "authored_theorems": sorted(authored_theorems),
        "authored_defs": sorted(authored_defs),
    }


def find_lean_binary() -> str:
    env_lean = os.environ.get("LEAN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    tc_dir = TOOLCHAIN.replace("/", "--").replace(":", "---")
    tc_bin = Path.home() / ".elan" / "toolchains" / tc_dir / "bin" / "lean"
    if tc_bin.is_file():
        return str(tc_bin)
    elan = shutil.which("elan")
    if elan:
        res = subprocess.run([elan, "which", "lean"], capture_output=True, text=True, check=False)
        if res.returncode == 0 and res.stdout.strip():
            return res.stdout.strip()
    lean = shutil.which("lean")
    if lean:
        return lean
    raise RuntimeError("Could not locate Lean binary")


def discover_lean_paths(extra_libs: list[Path] | None = None) -> list[Path]:
    paths: list[Path] = []
    if extra_libs:
        for p in extra_libs:
            resolved = p.resolve()
            if resolved.is_dir() and resolved not in paths:
                paths.append(resolved)

    lake_roots: list[Path] = [LEAN_ROOT]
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
        main_lean_root = common.parent / "experiments" / "integrated-correction" / "general-framework" / "generative-basis" / "lean"
        if main_lean_root.is_dir() and main_lean_root not in lake_roots:
            lake_roots.append(main_lean_root)

    for lr in lake_roots:
        local_lib = lr / ".lake" / "build" / "lib" / "lean"
        if local_lib.is_dir() and local_lib not in paths:
            paths.append(local_lib)
        pkgs_dir = lr / ".lake" / "packages"
        if pkgs_dir.is_dir():
            for pkg_lib in sorted(pkgs_dir.glob("*/.lake/build/lib/lean")):
                if pkg_lib.is_dir() and pkg_lib not in paths:
                    paths.append(pkg_lib)
    return paths


def run_lean_cmd(args: list[str], lean_bin: str, lean_paths: list[Path]) -> subprocess.CompletedProcess[str]:
    env = dict(os.environ)
    stdlib_dir = Path(lean_bin).resolve().parent.parent / "lib" / "lean"
    all_paths = [str(p) for p in lean_paths]
    if stdlib_dir.is_dir():
        all_paths.append(str(stdlib_dir))
    env["LEAN_PATH"] = os.pathsep.join(all_paths)
    env.setdefault("LEAN_NUM_THREADS", "1")
    return subprocess.run(
        [lean_bin, *args],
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
    lean_bin: str,
    extra_lean_paths: list[Path],
    staging_dir: Path | None = None,
) -> dict:
    """Compile unmodified `source_path` to a temp `.olean` and audit via Lean kernel."""
    ctx = (
        contextlib.nullcontext(str(staging_dir))
        if staging_dir is not None
        else tempfile.TemporaryDirectory(prefix="_sr3_l2_olean_", dir=str(HERE))
    )
    with ctx as td:
        tmp_dir = Path(td)
        parts = mod_name.split(".")
        olean_path = tmp_dir.joinpath(*parts).with_suffix(".olean")
        olean_path.parent.mkdir(parents=True, exist_ok=True)
        lean_paths = [tmp_dir, *extra_lean_paths]
        comp = run_lean_cmd(
            ["-DwarningAsError=true", "-o", str(olean_path), str(source_path)],
            lean_bin=lean_bin,
            lean_paths=lean_paths,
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
        proc = run_lean_cmd([str(audit_driver)], lean_bin=lean_bin, lean_paths=lean_paths)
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
                imp_mod = line.split("\t", 1)[1].strip()
                header_imports.append(imp_mod)
                for bad in forbidden_imports:
                    require(
                        not (imp_mod == bad or imp_mod.startswith(bad + ".")),
                        f"Kernel-reported forbidden direct import {imp_mod!r} in {source_path.name}",
                    )
                continue
            if line.startswith("AUDIT_TRANS_IMPORT\t"):
                imp_mod = line.split("\t", 1)[1].strip()
                transitive_imports.add(imp_mod)
                for bad in forbidden_imports:
                    require(
                        not (imp_mod == bad or imp_mod.startswith(bad + ".")),
                        f"Kernel-reported forbidden transitive import {imp_mod!r} in {source_path.name}",
                    )
                continue
            if not line.startswith("AUDIT_CONST\t"):
                continue
            parts_row = line.split("\t")
            require(len(parts_row) == 9, f"Malformed AUDIT_CONST line: {line!r}")
            _, kind, name, has_dr_str, parent_ind_str, is_ext_str, is_impl_str, is_uns_str, ax_str = parts_row
            total_env_constants += 1
            has_dr = has_dr_str == "true"
            parent_is_induct = parent_ind_str == "true"
            require(is_ext_str != "true", f"Forbidden @[extern] constant {name} in {source_path.name}")
            require(is_impl_str != "true", f"Forbidden @[implemented_by] constant {name} in {source_path.name}")
            require(is_uns_str != "true", f"Forbidden unsafe constant {name} in {source_path.name}")
            axs = sorted([a for a in ax_str.split(",") if a])
            require(kind not in ("axiom", "opaque"), f"Forbidden {kind} declaration {name} in {source_path.name}")
            bad_words = sorted(set(name_words(name)) & MARKET_WORDS)
            require(not bad_words, f"Market word {bad_words} in environment constant {name}")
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


def run_tampers(static_only: bool = False, extra_libs: list[Path] | None = None) -> bool:
    tamper_script = HERE / "test_structural_recurrence_dynamics_tampers.py"
    require(tamper_script.exists(), f"Missing tamper suite {tamper_script}")
    env = dict(os.environ)
    if static_only:
        env["SR3_L2_STATIC_ONLY"] = "1"
    if extra_libs:
        env["SR3_L2_EXTRA_LIBS"] = os.pathsep.join(str(p.resolve()) for p in extra_libs)
    proc = subprocess.run(
        [sys.executable, "-B", "-O", "-m", "unittest", str(tamper_script), "-v"],
        cwd=str(HERE),
        capture_output=True,
        text=True,
        check=False,
        env=env,
    )
    require(
        proc.returncode == 0,
        f"Negative tamper suite failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
    )
    return True


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify StructuralRecurrenceDynamics Lean package.")
    ap.add_argument("--static-only", action="store_true", help="Run EXACT_LEAN=0 static/anti-drift checks only.")
    ap.add_argument("--with-tampers", action="store_true", help="Run negative tamper controls.")
    ap.add_argument("--skip-tampers", action="store_true", help="Skip negative tamper controls.")
    ap.add_argument("--check-only", action="store_true", help="Validate committed verification receipt against disk.")
    ap.add_argument("--lib", action="append", default=[], help="Extra .olean directory path (repeatable).")
    args = ap.parse_args()

    extra_libs = [Path(p) for p in args.lib]

    if args.check_only:
        require(RECEIPT_FILE.is_file(), f"--check-only requires existing receipt {RECEIPT_FILE}")
        committed = json.loads(RECEIPT_FILE.read_text(encoding="utf-8"))
        require(committed.get("status") == "passed", "Committed receipt status != passed")
        require(committed.get("scope") == SCOPE, "Committed receipt scope differs from checker SCOPE")
        for mod_name, rel in (committed.get("source_paths") or {}).items():
            f = LEAN_ROOT / rel
            require(f.is_file(), f"Missing source file {rel}")
            require(
                sha256_file(f) == (committed.get("source_sha256") or {}).get(mod_name),
                f"Stale source hash for {rel}",
            )
        print(json.dumps({
            "mode": "check-only",
            "status": committed.get("status"),
            "python_optimize": not __debug__,
            "tampers_checked": committed.get("tampers_checked"),
            "total_authored_theorems": committed.get("total_authored_theorems"),
        }, ensure_ascii=False, indent=2))
        return 0

    static_summaries: dict[str, dict] = {}
    for spec in MODULE_SPECS:
        mod_name = spec["mod"]
        src_path = LEAN_ROOT / spec["rel"]
        require(src_path.is_file(), f"Missing source file {src_path}")
        static_summaries[mod_name] = scan_source(
            src_path,
            forbidden_imports=FORBIDDEN_IMPORTS,
            expected_theorems=spec["expected"],
            expect_import_only=(mod_name == PACKAGE),
        )

    if args.static_only:
        tampers_ok = False
        if args.with_tampers and not args.skip_tampers:
            tampers_ok = run_tampers(static_only=True, extra_libs=extra_libs)
        print(json.dumps({
            "mode": "static-only",
            "status": "passed",
            "exact_lean": 0,
            "python_optimize": not __debug__,
            "tampers_checked": tampers_ok,
            "modules": {k: len(v["authored_theorems"]) for k, v in static_summaries.items()},
        }, ensure_ascii=False, indent=2))
        return 0

    lean_bin = find_lean_binary()
    lean_paths = discover_lean_paths(extra_libs)
    modules_out: list[dict] = []
    source_paths: dict[str, str] = {}
    source_sha256: dict[str, str] = {}
    total_thms = 0
    total_defs = 0

    with tempfile.TemporaryDirectory(prefix="_sr3_l2_olean_", dir=str(HERE)) as shared_td:
        shared_dir = Path(shared_td)
        sr_core_src = LEAN_ROOT / "structural-recurrence" / "StructuralRecurrence" / "Core.lean"
        if sr_core_src.is_file():
            sr_core_out = shared_dir / "StructuralRecurrence" / "Core.olean"
            sr_core_out.parent.mkdir(parents=True, exist_ok=True)
            sr_comp = run_lean_cmd(
                ["-DwarningAsError=true", "-o", str(sr_core_out), str(sr_core_src)],
                lean_bin=lean_bin,
                lean_paths=[shared_dir, *lean_paths],
            )
            require(
                sr_comp.returncode == 0,
                f"Compile failed for StructuralRecurrence.Core dependency:\nSTDOUT:\n{sr_comp.stdout}\nSTDERR:\n{sr_comp.stderr}",
            )
        for spec in MODULE_SPECS:
            mod_name = spec["mod"]
            src_path = LEAN_ROOT / spec["rel"]
            audit = compile_and_audit_module(
                src_path,
                mod_name,
                allowed_authored=STANDARD_AXIOMS,
                allowed_compiler=STANDARD_AXIOMS,
                forbidden_imports=FORBIDDEN_IMPORTS,
                expected_theorems=spec["expected"],
                lean_bin=lean_bin,
                extra_lean_paths=lean_paths,
                staging_dir=shared_dir,
            )
            sha = sha256_file(src_path)
            modules_out.append({
                "module": mod_name,
                "file": spec["rel"],
                "sha256": sha,
                "layer": "L2",
                "layer_role": "L2-mathlib-quantitative-dynamics",
                "axiom_policy": "standard-mathlib",
                **audit,
            })
            source_paths[mod_name] = spec["rel"]
            source_sha256[mod_name] = sha
            total_thms += audit["authored_theorem_count"]
            total_defs += audit["authored_def_and_type_count"]

        tampers_ok = False if args.skip_tampers else run_tampers(static_only=False, extra_libs=[shared_dir, *extra_libs])

    checker_files = {
        "check_structural_recurrence_dynamics.py": sha256_file(HERE / "check_structural_recurrence_dynamics.py"),
    }
    tamper_path = HERE / "test_structural_recurrence_dynamics_tampers.py"
    if tamper_path.is_file():
        checker_files["test_structural_recurrence_dynamics_tampers.py"] = sha256_file(tamper_path)

    receipt = {
        "schema_version": 3,
        "package": PACKAGE,
        "bridge_module": PACKAGE,
        "row": "SR3-L2",
        "status": "passed",
        "python_optimize": not __debug__,
        "toolchain": TOOLCHAIN,
        "allowed_axioms": sorted(STANDARD_AXIOMS),
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "tampers_checked": tampers_ok,
        "scope": SCOPE,
        "source_paths": source_paths,
        "source_sha256": source_sha256,
        "checker_files": checker_files,
        "modules": modules_out,
        "total_authored_theorems": total_thms,
        "total_authored_declarations": total_thms + total_defs,
    }
    RECEIPT_FILE.write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "mode": "write-receipt",
        "status": receipt["status"],
        "python_optimize": receipt["python_optimize"],
        "tampers_checked": receipt["tampers_checked"],
        "total_authored_theorems": total_thms,
        "total_authored_declarations": receipt["total_authored_declarations"],
        "receipt": str(RECEIPT_FILE.relative_to(LEAN_ROOT)),
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
