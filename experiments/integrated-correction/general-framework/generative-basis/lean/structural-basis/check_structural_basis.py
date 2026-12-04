#!/usr/bin/env python3
"""Hardened `-B -O`-safe verifier for `StructuralBasis` (P2-1, 0-axiom `[]` Init-only).

Zero bare `assert` statements; every invariant uses `require(...)`.
Audits:
1. Stateful lexical comment & string stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`, preserving newlines).
2. Forbidden-token & import scanner (`sorry`, `sorryAx`, `admit`, `axiom`, `unsafe`,
   `implemented_by`, `extern`, `native_decide`, `skipKernelTC`, `opaque`, `partial`,
   `#eval`, `#guard_msgs`, `run_cmd`, `initialize`, `builtin_initialize`).
3. Fresh isolated `.olean` compilation with `-DwarningAsError=true` under
   `leanprover/lean4:v4.30.0-rc2` (0 errors, 0 warnings).
4. Full Lean kernel `Environment` audit via `Lean.collectAxioms`, `env.getModuleIdxFor?`,
   transitive `env.header.moduleData` DFS traversal (forbidding `Mathlib`, `OperationalSpace`,
   `UniversalKernel`, `QuantumOperatorLayer`, `ConstructiveSynthesis`, `Lean`, etc. anywhere
   in the transitive import closure), `Lean.isExtern`, `Lean.Compiler.getImplementedBy?`,
   and `isUnsafe`.
5. Frozen-path & single-`lakefile.toml` integrity checks.
6. Execution of `test_structural_basis_tampers.py` under `-B -O` unless `--skip-tampers` is passed.
7. Supports `--check-only` to validate live sources against the committed receipt without
   overwriting `utc`.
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

FORBIDDEN_TOKENS = (
    r"\bsorry\b",
    r"\bsorryAx\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bunsafe\b",
    r"@\[[^\]]*\bimplemented_by\b",
    r"@\[[^\]]*\bextern\b",
    r"\bnative_decide\b",
    r"skipKernelTC",
    r"\bopaque\b",
    r"\bpartial\b",
    r"\binitialize\b",
    r"\bbuiltin_initialize\b",
    r"\brun_cmd\b",
    r"#eval\b",
    r"#guard_msgs\b",
)

CORE_FORBIDDEN_IMPORTS = (
    "Mathlib",
    "OperationalSpace",
    "UniversalKernel",
    "QuantumOperatorLayer",
    "ConstructiveSynthesis",
    "Lean",
    "Batteries",
    "Aesop",
    "Qq",
    "ImportGraph",
    "ProofWidgets",
    "Plausible",
    "Cli",
)

FROZEN_EXACT_OR_PREFIXES = (
    "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/boundary-calculus/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json",
    "experiments/integrated-correction/general-framework/generative-basis/lean/lean-architecture.json",
)

FROZEN_BASENAMES = (
    "FOUNDATION-FREEZE-v1.json",
)

ALLOWED_COMPILER_AXIOMS = frozenset({"propext"})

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

MODULES: list[tuple[str, Path, frozenset[str]]] = [
    (
        "StructuralBasis.MinimalGenerators",
        HERE / "StructuralBasis" / "MinimalGenerators.lean",
        frozenset({
            "StructuralBasis.MinimalGenerators.padoa_two_model_refutes_def",
            "StructuralBasis.MinimalGenerators.core_not_independent",
            "StructuralBasis.MinimalGenerators.core_and_independent",
            "StructuralBasis.MinimalGenerators.core_forall_independent",
            "StructuralBasis.MinimalGenerators.core_eq_independent",
            "StructuralBasis.MinimalGenerators.core_zhe_independent",
            "StructuralBasis.MinimalGenerators.core_step_independent",
            "StructuralBasis.MinimalGenerators.core_reach_independent",
            "StructuralBasis.MinimalGenerators.core_factor_independent",
            "StructuralBasis.MinimalGenerators.core_measure_independent",
            "StructuralBasis.MinimalGenerators.core_indexical_independent",
            "StructuralBasis.MinimalGenerators.core_ought_independent",
            "StructuralBasis.MinimalGenerators.stratified_meta_diagonal_wall",
            "StructuralBasis.MinimalGenerators.po_iff_not_ke",
            "StructuralBasis.MinimalGenerators.he_iff_why_not",
            "StructuralBasis.MinimalGenerators.zhu_iff_zhi_yu",
            "StructuralBasis.MinimalGenerators.zhu_plural_iff_all",
            "StructuralBasis.MinimalGenerators.er_iff_eryi",
            "StructuralBasis.MinimalGenerators.mi_iff_wu",
            "StructuralBasis.MinimalGenerators.wang_iff_wu",
            "StructuralBasis.MinimalGenerators.mie_iff_wu",
            "StructuralBasis.MinimalGenerators.fei_iff_not_eq",
            "StructuralBasis.MinimalGenerators.wu_prohib_iff_not_ought",
            "StructuralBasis.MinimalGenerators.zhan_iff_zhi_yan",
            "StructuralBasis.MinimalGenerators.fouze_iff_not_then",
            "StructuralBasis.MinimalGenerators.buran_iff_not_so",
            "StructuralBasis.MinimalGenerators.suiran_iff_although_so",
            "StructuralBasis.MinimalGenerators.raner_iff_so_yet",
            "StructuralBasis.MinimalGenerators.yu_variant_iff_yu",
        }),
    ),
    (
        "StructuralBasis.ErlangenInvariance",
        HERE / "StructuralBasis" / "ErlangenInvariance.lean",
        frozenset({
            "StructuralBasis.ErlangenInvariance.preservesRel_isBisim",
            "StructuralBasis.ErlangenInvariance.erlangen_invariance_hierarchy",
            "StructuralBasis.ErlangenInvariance.g0_eq_not_bisimInvariant",
            "StructuralBasis.ErlangenInvariance.g1_strictly_above_g0",
            "StructuralBasis.ErlangenInvariance.g2_strictly_above_g1",
            "StructuralBasis.ErlangenInvariance.g3_strictly_above_g2",
            "StructuralBasis.ErlangenInvariance.g4_strictly_above_g3",
            "StructuralBasis.ErlangenInvariance.g5_strictly_above_g4",
            "StructuralBasis.ErlangenInvariance.erlangen_g0_g3_polymorphic_laws",
            "StructuralBasis.ErlangenInvariance.three_carrier_polymorphic_instantiation",
        }),
    ),
    (
        "StructuralBasis.FiberPolysemy",
        HERE / "StructuralBasis" / "FiberPolysemy.lean",
        frozenset({
            "StructuralBasis.FiberPolysemy.slotDisjoint_iff_lossless_polysemy",
            "StructuralBasis.FiberPolysemy.lossless_polysemy_iff_closed_fibers",
            "StructuralBasis.FiberPolysemy.slotCollision_refutes_lossless_polysemy",
            "StructuralBasis.FiberPolysemy.lawful_slot_polysemy_witness",
            "StructuralBasis.FiberPolysemy.same_slot_clique_causes_fw2_leak",
            "StructuralBasis.FiberPolysemy.dang_split_restores_lossless_and_fw2",
        }),
    ),
    (
        "StructuralBasis.ThreeTierBoundary",
        HERE / "StructuralBasis" / "ThreeTierBoundary.lean",
        frozenset({
            "StructuralBasis.ThreeTierBoundary.tierC_countermodel_over_tierB",
            "StructuralBasis.ThreeTierBoundary.noUpwardLeakage_reach_monotone",
            "StructuralBasis.ThreeTierBoundary.no_upward_leakage_acyclic",
            "StructuralBasis.ThreeTierBoundary.legacy_inversions_violate_no_upward_leakage",
            "StructuralBasis.ThreeTierBoundary.domain_hijack_breaks_polymorphism",
            "StructuralBasis.ThreeTierBoundary.natLtBool_true_iff",
            "StructuralBasis.ThreeTierBoundary.natLtBool_false_iff",
            "StructuralBasis.ThreeTierBoundary.firewall1_never_certified_by_finite_logs",
            "StructuralBasis.ThreeTierBoundary.valRejecting_fails",
            "StructuralBasis.ThreeTierBoundary.firewall2_normative_modals_param_indep",
            "StructuralBasis.ThreeTierBoundary.fw2_five_modals_non_entailment",
        }),
    ),
    (
        "StructuralBasis",
        HERE / "StructuralBasis.lean",
        frozenset(),
    ),
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_comments_lexical(src: str) -> str:
    """State-machine comment & string stripper preserving newlines in both comments and strings."""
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


def scan_source(path: Path, forbidden_imports: tuple[str, ...]) -> None:
    text = path.read_text(encoding="utf-8")
    code = strip_comments_lexical(text)
    for pat in FORBIDDEN_TOKENS:
        m = re.search(pat, code)
        require(m is None, f"Forbidden token {pat!r} found in {path.name}")
    for m in re.finditer(r"\bimport\b\s+(?:all\s+)?([A-Za-z0-9_.«»]+)", code):
        mod = m.group(1)
        for bad in forbidden_imports:
            require(
                not (mod == bad or mod.startswith(bad + ".")),
                f"Forbidden import {mod!r} in {path.name}",
            )


def run_lean_cmd(args: list[str], extra_lean_path: Path | None = None) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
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


def compile_and_audit_all() -> dict[str, dict]:
    results: dict[str, dict] = {}
    with tempfile.TemporaryDirectory(prefix="_sb_olean_", dir=str(HERE)) as td:
        tmp_dir = Path(td)
        for mod_name, source_path, expected_theorems in MODULES:
            rel_olean = Path(*mod_name.split(".")).with_suffix(".olean")
            olean_path = tmp_dir / rel_olean
            olean_path.parent.mkdir(parents=True, exist_ok=True)
            comp = run_lean_cmd(
                ["-DwarningAsError=true", "-o", str(olean_path), str(source_path)],
                extra_lean_path=tmp_dir,
            )
            require(
                comp.returncode == 0,
                f"Compile failed for {source_path.name}:\nSTDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}",
            )
            require(
                "warning:" not in (comp.stdout + comp.stderr).lower(),
                f"Unexpected Lean warning in {source_path.name}:\n{comp.stdout}\n{comp.stderr}",
            )

            audit_driver = tmp_dir / f"{mod_name.replace('.', '_')}EnvAudit.lean"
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
            proc = run_lean_cmd([str(audit_driver)], extra_lean_path=tmp_dir)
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
                    for bad in CORE_FORBIDDEN_IMPORTS:
                        require(
                            not (imp_mod == bad or imp_mod.startswith(bad + ".")),
                            f"Kernel-reported forbidden direct import {imp_mod!r} in {source_path.name}",
                        )
                    continue
                if line.startswith("AUDIT_TRANS_IMPORT\t"):
                    imp_mod = line.split("\t", 1)[1].strip()
                    transitive_imports.add(imp_mod)
                    for bad in CORE_FORBIDDEN_IMPORTS:
                        require(
                            not (imp_mod == bad or imp_mod.startswith(bad + ".")),
                            f"Kernel-reported forbidden transitive import {imp_mod!r} in {source_path.name}",
                        )
                    continue
                if not line.startswith("AUDIT_CONST\t"):
                    continue
                parts = line.split("\t")
                require(len(parts) == 9, f"Malformed AUDIT_CONST line: {line!r}")
                _, kind, name, has_dr_str, parent_ind_str, is_ext_str, is_impl_str, is_uns_str, ax_str = parts
                total_env_constants += 1
                has_dr = has_dr_str == "true"
                parent_is_induct = parent_ind_str == "true"
                require(is_ext_str != "true", f"Forbidden @[extern] constant {name} in {source_path.name}")
                require(is_impl_str != "true", f"Forbidden @[implemented_by] constant {name} in {source_path.name}")
                require(is_uns_str != "true", f"Forbidden unsafe constant {name} in {source_path.name}")
                axs = sorted([a for a in ax_str.split(",") if a])
                require(kind not in ("axiom", "opaque"), f"Forbidden {kind} declaration {name} in {source_path.name}")
                if is_compiler_helper(name, kind, has_dr, parent_is_induct):
                    extra = set(axs) - set(ALLOWED_COMPILER_AXIOMS)
                    require(not extra, f"Disallowed axioms {sorted(extra)} on compiler helper {name} in {source_path.name}")
                    compiler_helpers[name] = axs
                else:
                    require(
                        not axs,
                        f"Disallowed axioms {axs} on authored {kind} {name} in {source_path.name}",
                    )
                    if kind == "theorem":
                        authored_theorems[name] = axs
                    else:
                        authored_defs[name] = axs

            missing = expected_theorems - set(authored_theorems.keys())
            require(not missing, f"Expected theorems missing from environment in {source_path.name}: {sorted(missing)}")

            results[mod_name] = {
                "file": str(source_path.relative_to(LEAN_ROOT)),
                "sha256": sha256_file(source_path),
                "axiom_policy": "strict-zero-axiom (Init-only, axioms: [], zero Mathlib)",
                "header_imports": sorted(header_imports),
                "transitive_import_count": len(transitive_imports),
                "total_env_constants": total_env_constants,
                "authored_theorem_count": len(authored_theorems),
                "authored_def_and_type_count": len(authored_defs),
                "compiler_helper_count": len(compiler_helpers),
                "authored_theorems": dict(sorted(authored_theorems.items())),
                "authored_defs": dict(sorted(authored_defs.items())),
                "authored_union_axioms": sorted(
                    {a for axs in list(authored_theorems.values()) + list(authored_defs.values()) for a in axs}
                ),
                "compiler_helpers_with_axioms": dict(sorted((k, v) for k, v in compiler_helpers.items() if v)),
            }
    return results


def check_frozen_and_single_lakefile() -> list[str]:
    require(not (HERE / "lakefile.toml").exists(), "Forbidden standalone lakefile.toml in structural-basis/")
    proc = subprocess.run(
        ["git", "diff", "--name-only", "main...HEAD"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc.returncode == 0, f"git diff failed: {proc.stderr}")
    proc_wt = subprocess.run(
        ["git", "status", "--porcelain"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc_wt.returncode == 0, f"git status failed: {proc_wt.stderr}")
    changed = set(line.strip() for line in proc.stdout.splitlines() if line.strip())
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
        if any(p.startswith(pref) for pref in FROZEN_EXACT_OR_PREFIXES)
        or Path(p).name in FROZEN_BASENAMES
    ]
    require(not violations, f"Frozen paths modified: {violations}")
    return sorted(changed)


def run_tampers() -> bool:
    tamper_script = HERE / "test_structural_basis_tampers.py"
    require(tamper_script.exists(), f"Missing tamper suite {tamper_script}")
    proc = subprocess.run(
        [sys.executable, "-B", "-O", "-m", "unittest", tamper_script.stem, "-v"],
        cwd=str(HERE),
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
    ap.add_argument("--skip-tampers", action="store_true", help="Skip tamper execution (marks tampers_checked=false)")
    ap.add_argument(
        "--check-only",
        action="store_true",
        help="Verify sources, kernel audit, tampers, and existing receipt match without overwriting receipt UTC",
    )
    args = ap.parse_args()

    out_path = HERE / "structural-basis-verification.json"
    check_frozen_and_single_lakefile()
    for _, src_path, _ in MODULES:
        require(src_path.exists(), f"Missing {src_path}")
        scan_source(src_path, CORE_FORBIDDEN_IMPORTS)

    modules_audit = compile_and_audit_all()
    tampers_ok = False if args.skip_tampers else run_tampers()

    total_theorems = sum(m["authored_theorem_count"] for m in modules_audit.values())
    total_defs = sum(m["authored_def_and_type_count"] for m in modules_audit.values())
    union_axioms = sorted(
        {a for m in modules_audit.values() for a in m["authored_union_axioms"]}
    )
    source_paths = {mod: m["file"] for mod, m in modules_audit.items()}
    source_sha256 = {mod: m["sha256"] for mod, m in modules_audit.items()}

    if args.check_only:
        require(out_path.exists(), f"--check-only requires existing receipt {out_path}")
        committed = json.loads(out_path.read_text(encoding="utf-8"))
        require(committed.get("status") == "passed", "Committed receipt status != passed")
        require(committed.get("tampers_checked") is True, "Committed receipt tampers_checked != True")
        require(committed.get("modules") == modules_audit, "Committed receipt modules differ from live kernel audit")
        print(json.dumps({
            "mode": "check-only",
            "status": "passed",
            "python_optimize": not __debug__,
            "frozen_paths_checked_untouched": True,
            "tampers_checked": tampers_ok,
            "authored_theorems": total_theorems,
            "authored_declarations": total_theorems + total_defs,
            "authored_axioms": union_axioms,
            "receipt_preserved": True,
        }, ensure_ascii=False, indent=2))
        return 0

    receipt = {
        "schema_version": 1,
        "package": "StructuralBasis",
        "row": "P2-1",
        "status": "passed",
        "python_optimize": not __debug__,
        "toolchain": TOOLCHAIN,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "frozen_paths_checked_untouched": True,
        "tampers_checked": tampers_ok,
        "source_paths": source_paths,
        "source_sha256": source_sha256,
        "modules": modules_audit,
        "authored_theorems": total_theorems,
        "authored_declarations": total_theorems + total_defs,
        "authored_axioms": union_axioms,
    }
    out_path.write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "mode": "write-receipt",
        "status": receipt["status"],
        "python_optimize": receipt["python_optimize"],
        "frozen_paths_checked_untouched": receipt["frozen_paths_checked_untouched"],
        "tampers_checked": receipt["tampers_checked"],
        "authored_theorems": receipt["authored_theorems"],
        "authored_declarations": receipt["authored_declarations"],
        "authored_axioms": receipt["authored_axioms"],
        "receipt": str(out_path),
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
