#!/usr/bin/env python3
"""Hardened `-O`-safe verifier for `AestheticMirrorHA4` (`Row HA4`: 2 L1 0-axiom + 1 L2 Mathlib + root).

Zero bare `assert` statements; every invariant uses `require(...)`.
Audits:
1. Stateful lexical comment & string stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`, preserving newlines).
2. Forbidden-token & multi-line import scanner (`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`,
   `extern`, `native_decide`, `skipKernelTC`, `opaque`, `partial`, `lemma`, `private`, `class`, `instance`,
   `#eval`, `#reduce`, `#exit`, or forbidden `UniversalKernel`/`QuantumOperatorLayer`/`Mathlib` in L1).
3. Unmodified `.olean` compilation under `leanprover/lean4:v4.30.0-rc2` (`-DwarningAsError=true`,
   0 errors, 0 warnings) using strict single-threaded env (`LEAN_NUM_THREADS=1`, `BECOMING_LEAN_SLOTS=1`).
4. Full Lean kernel `Environment` audit via `Lean.collectAxioms`, `env.getModuleIdxFor?`, **transitive**
   `env.header.moduleData` DFS traversal, `Lean.isExtern`, `Lean.Compiler.getImplementedBy?`, `isUnsafe`,
   and non-source-ranged compiler-helper checks.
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
REPO_ROOT = LEAN_ROOT.parents[3]
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"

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
    r"\blemma\b",
    r"\bprivate\b",
    r"\bclass\b",
    r"\binstance\b",
    r"#eval\b",
    r"#reduce\b",
    r"#exit\b",
)
CORE_FORBIDDEN_IMPORTS = ("Mathlib", "QuantumOperatorLayer", "UniversalKernel")
PHASE_FORBIDDEN_IMPORTS = ("QuantumOperatorLayer", "UniversalKernel")

SCOPE = (
    "Formal Theory (`理 ⊢`) Lean 4 verification for `Row HA4` (`AestheticMirrorHA4`) "
    "across two zero-axiom Init-only L1 modules (ProbeAliasingObstruction, MultiCycleGraphFrustration) "
    "and one standard-Mathlib L2 module (AsymmetricTwoTimescaleISS) plus root barrel. "
    "Formalizes WALL-HA3-2 same-origin probe aliasing and constructive minimum distinct-origin coverage "
    "(k <= P) with cross-origin restoration, generalizes Z/mZ holonomy to multi-cycle graph conservation "
    "and additive disjoint-cycle frustration (contrasted against shared-edge absorption), and constructs "
    "an asymmetric fast-slow nonlinear quadratic-ISS witness (`paramSatPhi (1/3)` gain 1 stabilized by "
    "`paramSatPhi (1/6)` gain 1/4) plus non-degenerate `独 ⊭` and `验 ⊭` walls. "
    "Limitations and failure walls: theorems hold only inside explicit finite-binary, closed-cycle, or "
    "scalar quadratic-ISS models (Rule 2 empirical correspondence boundary), finite passing traces never "
    "certify eternal confluence (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`), formal counterexamples defeat "
    "viability under runaway linear gain, DualTimescale frozen slow weights, or single-step shock R < eps^2 "
    "(matching WALL-HA3-2 same-origin probe aliasing in empirical trials), and mechanistic invariants never "
    "entail ethical selections (`独 ⊭`)."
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
        "mod": "AestheticMirrorHA4.ProbeAliasingObstruction",
        "rel": "aesthetic-mirror-ha4/AestheticMirrorHA4/ProbeAliasingObstruction.lean",
        "layer": "L1",
        "expected": frozenset({
            "AestheticMirrorHA4.aliased_probe_blind_to_uncovered_face",
            "AestheticMirrorHA4.probe_aliasing_prefix_sound_monitor_passes_bad",
            "AestheticMirrorHA4.distinct_origin_coverage_lower_bound",
            "AestheticMirrorHA4.cross_origin_probe_restores_separation",
            "AestheticMirrorHA4.probe_aliasing_boundary_separations",
        }),
    },
    {
        "mod": "AestheticMirrorHA4.MultiCycleGraphFrustration",
        "rel": "aesthetic-mirror-ha4/AestheticMirrorHA4/MultiCycleGraphFrustration.lean",
        "layer": "L1",
        "expected": frozenset({
            "AestheticMirrorHA4.local_gauge_shift_preserves_cycle_residual_mod",
            "AestheticMirrorHA4.disjoint_frustrated_cycles_additive_unmet_lower_bound",
            "AestheticMirrorHA4.weighted_multicycle_frustration_lower_bound",
            "AestheticMirrorHA4.shared_edge_frustration_absorption_witness",
        }),
    },
    {
        "mod": "AestheticMirrorHA4.AsymmetricTwoTimescaleISS",
        "rel": "aesthetic-mirror-ha4/AestheticMirrorHA4/AsymmetricTwoTimescaleISS.lean",
        "layer": "L2",
        "expected": frozenset({
            "AestheticMirrorHA4Dynamics.asymmetric_nonlinear_iss_viable_with_fast_gain_ge_one",
            "AestheticMirrorHA4Dynamics.asymmetric_nonlinear_iss_witness_tuple",
            "AestheticMirrorHA4Dynamics.asymmetric_iss_failure_counterexamples",
            "AestheticMirrorHA4Dynamics.asymmetric_iss_boundary_separations",
        }),
    },
    {
        "mod": "AestheticMirrorHA4",
        "rel": "aesthetic-mirror-ha4/AestheticMirrorHA4.lean",
        "layer": "L2",
        "expected": frozenset(),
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
    code = strip_comments_lexical(text)
    for pat in FORBIDDEN_TOKENS:
        m = re.search(pat, code)
        if m is not None:
            require(False, f"Forbidden token {m.group(0)!r} ({pat!r}) in {path.name}")
    for m in re.finditer(r"\bimport\b\s+(?:all\s+)?([A-Za-z0-9_.«»]+)", code):
        mod = m.group(1)
        for bad in forbidden_imports:
            require(
                not (mod == bad or mod.startswith(bad + ".")),
                f"Forbidden import {mod!r} in {path.name}",
            )


def run_lean_cmd(args: list[str], extra_lean_path: Path | None = None) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    env["BECOMING_LEAN_SLOTS"] = "1"
    env["BECOMING_JOBS"] = "1"
    if extra_lean_path is not None:
        cmd = [
            "lake",
            f"+{TOOLCHAIN}",
            "env",
            "sh",
            "-c",
            f'LEAN_PATH="{extra_lean_path}:$LEAN_PATH" exec lean "$@"',
            "sh",
            *args,
        ]
    else:
        cmd = ["lake", f"+{TOOLCHAIN}", "env", "lean", *args]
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
        else tempfile.TemporaryDirectory(prefix="_ha4_olean_", dir=str(HERE))
    )
    with ctx as td:
        tmp_dir = Path(td)
        parts = mod_name.split(".")
        olean_path = tmp_dir.joinpath(*parts).with_suffix(".olean")
        olean_path.parent.mkdir(parents=True, exist_ok=True)
        lp = ":".join([str(tmp_dir)] + [str(p) for p in (extra_lean_paths or [])])
        comp = run_lean_cmd(["-DwarningAsError=true", "-o", str(olean_path), str(source_path)], extra_lean_path=Path(lp))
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
        proc = run_lean_cmd([str(audit_driver)], extra_lean_path=Path(lp))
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
    tamper_script = HERE / "test_aesthetic_mirror_ha4_tampers.py"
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


def run_static_only() -> int:
    root_path = HERE / "AestheticMirrorHA4.lean"
    require(root_path.exists(), f"Missing {root_path}")
    scan_source(root_path, PHASE_FORBIDDEN_IMPORTS)
    scanned: list[str] = []
    for spec in MODULE_SPECS:
        src_path = LEAN_ROOT / spec["rel"]
        require(src_path.exists(), f"Missing {src_path}")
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
        "exact_lean": 0,
    }, ensure_ascii=False, indent=2))
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--with-tampers", action="store_true", help="Run negative tamper suite (default on)")
    ap.add_argument("--skip-tampers", action="store_true")
    ap.add_argument("--check-only", action="store_true")
    ap.add_argument("--static-only", action="store_true", help="Run lexical/import scan + non-Lean tampers without invoking Lean")
    args = ap.parse_args()

    if args.static_only or os.environ.get("EXACT_LEAN") == "0":
        return run_static_only()

    root_path = HERE / "AestheticMirrorHA4.lean"
    out_path = HERE / "aesthetic-mirror-ha4-verification.json"
    require(root_path.exists(), f"Missing {root_path}")
    scan_source(root_path, PHASE_FORBIDDEN_IMPORTS)

    modules_out: list[dict] = []
    source_paths: dict[str, str] = {}
    source_sha256: dict[str, str] = {}
    total_thms = 0
    total_defs = 0

    with tempfile.TemporaryDirectory(prefix="_ha4_olean_", dir=str(HERE)) as shared_td:
        shared_dir = Path(shared_td)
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
                "layer_role": "L1-zero-axiom-core" if is_l1 else "L2-mathlib-phase-transitions",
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
        "package": "AestheticMirrorHA4",
        "bridge_module": "AestheticMirrorHA4",
        "row": "HA4",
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
