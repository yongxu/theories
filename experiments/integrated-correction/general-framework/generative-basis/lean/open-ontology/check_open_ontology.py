#!/usr/bin/env python3
"""AI-written (28 November 2026) canonical Tier B verifier for OpenOntology.

Pure stdlib + repo helpers, safe under `python3 -B -O` (uses explicit `require`, never `assert`).
Compiles the full import closure of `OpenOntology` cleanly across:
  1. `OpenOntology.Core` (`L1`, `Init` + frozen `Becoming.*` + `GenerativeViability.Core` +
     `ScaleIrreducibility.Core`, strictly 0 Mathlib imports & 0 authored axioms),
  2. `OpenOntology.ScaleCondensation` (`L1`, `Init` + frozen `Becoming.*` + `OpenOntology.Core`,
     strictly 0 Mathlib imports & 0 authored axioms),
  3. `OpenOntology.ContinuousCondensation` (`L2`, whitelisted Mathlib + `ObservationalFidelity` +
     `UniversalKernel`),
  4. `OpenOntology.OperatorTower` (`L3`, whitelisted Mathlib + `QuantumOperatorLayer.*` +
     `ScaleIrreducibility.OperatorBoundary`),
  5. `OpenOntology.CrossLayerCondensation` (`L1`–`L3` master table synthesis + 4-dimension `not_entails`),
  6. `OpenOntology` (package root re-export, 0 declarations),
audits kernel environment constants (including inductive constructors), declaration hygiene,
`MARKET_WORDS`, pre-built Mathlib whitelist, and axiom footprints, and writes
`open-ontology-verification.json` + retained artifacts under `open-ontology-checks/<utc>/`.
Pass `--with-tampers` to also run the negative semantic tamper suite in
`test_open_ontology_tampers.py`.
"""
from __future__ import annotations

import argparse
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
import threading
import time

sys.dont_write_bytecode = True

PACKAGE_DIR = Path(__file__).resolve().parent
LEAN_ROOT = PACKAGE_DIR.parent
BECOMING_DIR = LEAN_ROOT / "becoming"
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
if str(BECOMING_DIR) not in sys.path:
    sys.path.insert(0, str(BECOMING_DIR))

import check_becoming as core  # noqa: E402
import module_checker as mc  # noqa: E402

MANIFEST_FILE = LEAN_ROOT / "periphery-manifest.json"
TOOLCHAIN_FILE = LEAN_ROOT / "lean-toolchain"
TOOLCHAIN = (
    TOOLCHAIN_FILE.read_text(encoding="utf-8").strip()
    if TOOLCHAIN_FILE.is_file()
    else "leanprover/lean4:v4.30.0-rc2"
)
DEFAULT_MATHLIB_REVISION = (
    json.loads(MANIFEST_FILE.read_text(encoding="utf-8")).get("mathlib_revision", "")
    if MANIFEST_FILE.is_file()
    else "ea11ccc0c5c7c4c562742e918fe2e0b2814a58aa"
)

PACKAGE_MODULES = (
    "OpenOntology.Core",
    "OpenOntology.ScaleCondensation",
    "OpenOntology.ContinuousCondensation",
    "OpenOntology.OperatorTower",
    "OpenOntology.CrossLayerCondensation",
    "OpenOntology",
)
PACKAGE_MODULE_SET = frozenset(PACKAGE_MODULES)
CORE_ONLY_MODULES = frozenset({
    "OpenOntology.Core",
    "OpenOntology.ScaleCondensation",
})
TARGET_MODULE = "OpenOntology"
BRIDGE_MODULE = "OpenOntology"
RECEIPT_FILE = PACKAGE_DIR / "open-ontology-verification.json"
RETAINED_DIR = PACKAGE_DIR / "open-ontology-checks"
TAMPER_SCRIPT = PACKAGE_DIR / "test_open_ontology_tampers.py"
REPO_ROOT = LEAN_ROOT.parents[4]
FOUNDATION_FREEZE_FILE = REPO_ROOT / "_process" / "FOUNDATION-FREEZE-v1.json"
FROZEN_CORE_RECEIPT = BECOMING_DIR / "becoming-verification.json"
EXPECTED_FROZEN_CORE_RECEIPT_SHA256 = "11aa9bc07acf4794b55e276a2e7c0893b29c613b8f8cf209f6f5dd1a51a6a976"

EXTERNAL_ROOTS = frozenset({"Init", "Std", "Lean", "Mathlib"})
STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
ZERO_AXIOMS = frozenset()
TIMEOUT = int(os.environ.get("LEAN_TIMEOUT", "900"))

DISALLOWED_TOKENS = re.compile(
    r"\b(?:lemma|class|opaque|private|sorry|admit|axiom|unsafe|native_decide|implemented_by|run_cmd|elab|elab_rules|macro|macro_rules)\b|debug\.skipKernelTC"
)
UNNAMED_INSTANCE = re.compile(r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:scoped|local)?\s*instance\b(?:\s*[:(\[{])")

INDUCT_DR_SUFFIXES = mc.STRUCT_DR_SUFFIXES | {
    "ctorElim",
    "below",
    "brecOn",
    "ibelow",
    "binductionOn",
}
INDUCT_AUX_SUFFIXES = mc.STRUCT_AUX_SUFFIXES | {
    "ctorElim",
    "ctorElimType",
    "below",
    "brecOn",
    "brecOn.go",
    "brecOn.eq",
    "ibelow",
    "binductionOn",
}
SIZEOF_AUX_RE = re.compile(r"^_sizeOf_\d+$")


def require(cond: bool, msg: object = "") -> None:
    if not cond:
        raise RuntimeError(str(msg) if msg else "OpenOntology verification check failed")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def resolve_lean_binary() -> tuple[list[str], Path, str]:
    env_lean = os.environ.get("LEAN")
    if env_lean:
        cand = Path(env_lean).expanduser().resolve()
        require(cand.is_file(), f"LEAN binary missing: {cand}")
    else:
        which_proc = subprocess.run(
            ["elan", "which", "lean"],
            cwd=str(LEAN_ROOT),
            capture_output=True,
            text=True,
        )
        if which_proc.returncode == 0 and which_proc.stdout.strip():
            cand = Path(which_proc.stdout.strip()).resolve()
        else:
            tc_dir = TOOLCHAIN.replace("/", "--").replace(":", "---")
            cand = (Path.home() / ".elan" / "toolchains" / tc_dir / "bin" / "lean").resolve()
    require(cand.is_file(), f"Lean binary not found: {cand}")
    ver = subprocess.run([str(cand), "--version"], capture_output=True, text=True, check=True)
    lean_version = ver.stdout.strip().splitlines()[0]
    short_ver = TOOLCHAIN.split(":v", 1)[-1]
    require(
        re.match(rf"^Lean \(version {re.escape(short_ver)}(?:,|\)|\s|$)", lean_version) is not None,
        f"Lean version mismatch: got {lean_version!r}, expected toolchain {TOOLCHAIN!r}",
    )
    return [str(cand)], cand, lean_version


def resolve_mathlib_project() -> Path:
    env_proj = os.environ.get("SYSTEMS_MATHLIB_PROJECT")
    if env_proj:
        cand = Path(env_proj).expanduser().resolve()
        if (cand / "lake-manifest.json").is_file() and (cand / ".lake/packages/mathlib").is_dir():
            return cand
    if (LEAN_ROOT / "lake-manifest.json").is_file() and (LEAN_ROOT / ".lake/packages/mathlib").is_dir():
        return LEAN_ROOT
    common_proc = subprocess.run(
        ["git", "rev-parse", "--git-common-dir"],
        cwd=str(LEAN_ROOT),
        capture_output=True,
        text=True,
    )
    if common_proc.returncode == 0 and common_proc.stdout.strip():
        common_git = Path(common_proc.stdout.strip())
        if not common_git.is_absolute():
            common_git = (LEAN_ROOT / common_git).resolve()
        else:
            common_git = common_git.resolve()
        common_lean = common_git.parent / "experiments/integrated-correction/general-framework/generative-basis/lean"
        if (common_lean / "lake-manifest.json").is_file() and (common_lean / ".lake/packages/mathlib").is_dir():
            return common_lean
    fallback = (Path.home() / "repos/生生不息").resolve()
    require(
        (fallback / "lake-manifest.json").is_file() and (fallback / ".lake/packages/mathlib").is_dir(),
        f"Could not resolve Mathlib project containing lake-manifest.json and .lake/packages/mathlib (checked LEAN_ROOT, git-common-dir, {fallback})",
    )
    return fallback


def mathlib_paths(
    mathlib_revision: str = DEFAULT_MATHLIB_REVISION,
    toolchain: str = TOOLCHAIN,
) -> tuple[Path, list[Path]]:
    project = resolve_mathlib_project()
    manifest = json.loads((project / "lake-manifest.json").read_text(encoding="utf-8"))
    packages = project / manifest.get("packagesDir", ".lake/packages")
    ml_rev = next(p for p in manifest["packages"] if p["name"] == "mathlib")["rev"]
    require(ml_rev == mathlib_revision, f"Mathlib revision mismatch in lake-manifest.json: {ml_rev} != {mathlib_revision}")
    head_rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=packages / "mathlib", text=True).strip()
    require(head_rev == mathlib_revision, f"Mathlib git HEAD mismatch: {head_rev} != {mathlib_revision}")
    ml_tc = (packages / "mathlib/lean-toolchain").read_text(encoding="utf-8").strip()
    require(ml_tc == toolchain, f"Mathlib lean-toolchain mismatch: {ml_tc} != {toolchain}")
    libs = [p / ".lake/build/lib/lean" for p in sorted(packages.iterdir()) if (p / ".lake/build/lib/lean").is_dir()]
    require(libs, f"No prebuilt package .olean dirs found under {packages}")
    return packages, libs


def build_module_index() -> dict[str, list[Path]]:
    index = core.module_index()
    package_roots = (
        LEAN_ROOT / "operational-space",
        LEAN_ROOT / "universal-kernel",
        LEAN_ROOT / "quantum-operator-layer",
        LEAN_ROOT / "generative-viability",
        LEAN_ROOT / "scale-irreducibility",
        (LEAN_ROOT.parent.parent.parent.parent / "shared-encounter" / "lean").resolve(),
        PACKAGE_DIR,
    )
    for pkg_root in package_roots:
        if not pkg_root.is_dir():
            continue
        for p in sorted(pkg_root.rglob("*.lean")):
            rel = p.relative_to(pkg_root)
            if any(part.startswith(".") or part.endswith("-checks") for part in rel.parts):
                continue
            mod_name = ".".join(rel.with_suffix("").parts)
            index[mod_name] = [p]
    return index


def resolve_closure(index: dict[str, list[Path]], target: str) -> tuple[list[str], list[str]]:
    order: list[str] = []
    seen: set[str] = set()
    mathlib_imports: set[str] = set()

    def visit(name: str) -> None:
        root = name.split(".")[0]
        if root in EXTERNAL_ROOTS:
            if root == "Mathlib":
                mathlib_imports.add(name)
            return
        if name in seen:
            return
        paths = index.get(name, [])
        require(len(paths) == 1, f"Ambiguous or missing Lean module {name!r}: {[str(p) for p in paths]}")
        seen.add(name)
        for dep in core.imports_of(paths[0].read_bytes()):
            visit(dep)
        order.append(name)

    visit(target)
    return order, sorted(mathlib_imports)


DISALLOWED_MATHLIB_FRAGMENTS = ("Sorry", "sorry", "ExtractGoal", "Testing", "Arbitrary")


def check_mathlib_whitelist(packages_dir: Path, mathlib_imports: list[str]) -> None:
    ml_lib = packages_dir / "mathlib/.lake/build/lib/lean"
    require(ml_lib.is_dir(), f"Missing built Mathlib lib dir: {ml_lib}")
    for mod in mathlib_imports:
        require(
            mod.startswith("Mathlib."),
            f"Unexpected non-Mathlib entry in mathlib_imports: {mod}",
        )
        require(
            not any(frag in mod for frag in DISALLOWED_MATHLIB_FRAGMENTS),
            f"Disallowed Mathlib import: {mod}",
        )
        rel_olean = mod.replace(".", "/") + ".olean"
        require((ml_lib / rel_olean).is_file(), f"Unbuilt Mathlib import (missing .olean): {rel_olean}")


def scan_package_sources(sources: dict[str, bytes]) -> dict[str, list[dict[str, str]]]:
    registries: dict[str, list[dict[str, str]]] = {}
    for mod_name in PACKAGE_MODULES:
        src_text = sources[mod_name].decode("utf-8")
        code = mc.strict_code_only(src_text)
        m_bad = DISALLOWED_TOKENS.search(code)
        require(m_bad is None, f"[{mod_name}] Forbidden Lean token `{m_bad.group(0) if m_bad else ''}` in source")
        require(UNNAMED_INSTANCE.search(code) is None, f"[{mod_name}] Unnamed typeclass instance found")
        if mod_name == TARGET_MODULE:
            # Root re-export barrel must declare ZERO constants/theorems/defs/evals
            for idx, line in enumerate(code.splitlines(), start=1):
                s = line.strip()
                if not s or s.startswith("import "):
                    continue
                if mc.DECL_HDR.match(line) or s.startswith(("#eval", "#print", "#check", "open ")):
                    raise RuntimeError(
                        f"[{mod_name}] Root re-export module must not contain declarations or commands (line {idx}: {s!r})"
                    )
            registries[mod_name] = []
        else:
            reg = mc.strict_scan(src_text, mod_name)
            for item in reg:
                bad_words = sorted(set(core.name_words(item["name"])) & core.MARKET_WORDS)
                require(not bad_words, f"[{mod_name}] Market word(s) {bad_words} in declaration {item['name']}")
            require(len(reg) > 0, f"[{mod_name}] Empty declaration registry")
            registries[mod_name] = reg
    return registries


AUX_SUFFIX_RE = re.compile(
    r"^(?:_proof_\d+(?:_\d+)*|_simp_\d+(?:_\d+)*|match_\d+(?:_\d+)*|eq_\d+|eq_def|_f|_aux_\d+|_unsafe_rec|_sunfold|mutual_\d+)$"
)
IMPORTED_CONGR_RE = re.compile(r"^([A-Za-z_][A-Za-z0-9_.']*)\.(?:eq_\d+|eq_def|congr_simp|match_\d+.*)$")


def _ctor_suffixes(parent: str, ctors: set[str]) -> set[str]:
    prefix = parent + "."
    return {c[len(prefix) :] for c in ctors if c.startswith(prefix)}


def _is_ctor_dr_suffix(suf: str, ctor_sufs: set[str]) -> bool:
    if suf in ctor_sufs:
        return True
    for cs in ctor_sufs:
        if suf in (f"{cs}.noConfusion", f"{cs}.elim"):
            return True
    return False


def _is_ctor_aux_suffix(suf: str, ctor_sufs: set[str]) -> bool:
    if _is_ctor_dr_suffix(suf, ctor_sufs):
        return True
    for cs in ctor_sufs:
        if suf in (
            f"{cs}._flat_ctor",
            f"{cs}.inj",
            f"{cs}.injEq",
            f"{cs}.sizeOf_spec",
        ):
            return True
    return False


def audit_open_ontology_env(
    env_output: str,
    registry: list[dict[str, str]],
    target: str,
    allowed_axioms: frozenset[str],
) -> tuple[dict, dict[str, set[str]], dict[str, set[str]]]:
    """Strict kernel environment constant & import audit matching `module_checker` plus inductive constructors and `_unsafe_rec`/`_sunfold`/imported `.congr_simp`."""
    comp_priv_re = mc.compiler_private_re(target)
    done = re.search(r"^ENV_AUDIT_DONE COUNT=(\d+)$", env_output, re.M)
    require(done is not None, f"[{target}] Missing ENV_AUDIT_DONE in audit output")
    reported_count = int(done.group(1))
    direct_imports = sorted({m.group(1).strip() for m in re.finditer(r"^ENV_DIRECT_IMPORT\t([^\t\n]+)$", env_output, re.M)})
    all_imports = sorted({m.group(1).strip() for m in re.finditer(r"^ENV_IMPORT\t([^\t\n]+)$", env_output, re.M)})
    require(len(all_imports) > 0, f"[{target}] Missing ENV_IMPORT entries in audit output")
    struct_fields: dict[str, set[str]] = {}
    for sm in re.finditer(r"^ENV_STRUCT\t([^\t\n]+)\t\[([^\]]*)\]$", env_output, re.M):
        struct_fields[sm.group(1).strip()] = {f.strip() for f in sm.group(2).split(",") if f.strip()}
    induct_ctors: dict[str, set[str]] = {}
    for im in re.finditer(r"^ENV_INDUCT\t([^\t\n]+)\t\[([^\]]*)\]$", env_output, re.M):
        induct_ctors[im.group(1).strip()] = {c.strip() for c in im.group(2).split(",") if c.strip()}

    env_consts: dict[str, tuple[list[str], bool, bool, bool, str, bool]] = {}
    all_axioms: set[str] = set()
    compiler_priv_count = 0
    for m in re.finditer(
        r"^ENV_CONST\t([^\t\n]+)\t\[([^\]]*)\]\t(true|false)\t(true|false)\t(true|false)\t([^\t\n]*)\t(true|false)$",
        env_output,
        re.M,
    ):
        cname = m.group(1).strip()
        axs = sorted(a.strip() for a in m.group(2).split(",") if a.strip())
        is_inst, has_dr, eq_stem_imp = m.group(3) == "true", m.group(4) == "true", m.group(5) == "true"
        eq_stem_mod = m.group(6).strip()
        eq_stem_is_ctor = m.group(7) == "true"
        if "._private." in cname or cname.startswith("_private."):
            require(
                comp_priv_re.fullmatch(cname) is not None and not has_dr and not is_inst,
                f"[{target}] Unclassified private constant in environment: {cname}",
            )
            compiler_priv_count += 1
        require(set(axs) <= set(allowed_axioms), f"[{target}] Disallowed axioms in {cname}: {axs}")
        bad_words = sorted(set(core.name_words(cname)) & core.MARKET_WORDS)
        require(
            cname in core.MARKET_ALLOWED or not bad_words,
            f"[{target}] Market word(s) {bad_words} in environment constant {cname}",
        )
        env_consts[cname] = (axs, is_inst, has_dr, eq_stem_imp, eq_stem_mod, eq_stem_is_ctor)
        all_axioms.update(axs)

    require(
        len(env_consts) == reported_count and reported_count >= len(registry),
        f"[{target}] Environment count mismatch: parsed={len(env_consts)}, reported={reported_count}, registry={len(registry)}",
    )
    missing = [item["name"] for item in registry if item["name"] not in env_consts]
    require(not missing, f"[{target}] Registry declarations missing from environment: {missing}")

    reg_kinds = {item["name"]: item["kind"] for item in registry}
    all_imports_set = set(all_imports)
    ctor_suf_map = {
        p: _ctor_suffixes(p, induct_ctors.get(p, set()))
        for p, kind in reg_kinds.items()
        if kind in ("structure", "inductive")
    }
    for cname, (_, is_inst, has_dr, eq_stem_imp, eq_stem_mod, eq_stem_is_ctor) in env_consts.items():
        if is_inst:
            is_size_of = any(
                reg_kinds.get(p) in ("structure", "inductive") and cname == f"{p}._sizeOf_inst"
                for p in reg_kinds
            )
            require(is_size_of or reg_kinds.get(cname) == "instance", f"[{target}] Unnamed instance: {cname}")
        if has_dr and cname not in reg_kinds:
            struct_dr = any(
                reg_kinds.get(p) in ("structure", "inductive")
                and cname.startswith(p + ".")
                and (
                    cname[len(p) + 1 :] in INDUCT_DR_SUFFIXES
                    or cname[len(p) + 1 :] in struct_fields.get(p, set())
                    or _is_ctor_dr_suffix(cname[len(p) + 1 :], ctor_suf_map.get(p, set()))
                )
                for p in reg_kinds
            )
            require(struct_dr, f"[{target}] Authored declaration missing from registry: {cname}")
        if cname in reg_kinds or comp_priv_re.fullmatch(cname):
            continue
        matched = False
        for p, kind in reg_kinds.items():
            if cname.startswith(p + "."):
                suf = cname[len(p) + 1 :]
                if not has_dr and not is_inst and AUX_SUFFIX_RE.fullmatch(suf):
                    matched = True
                    break
                if kind in ("structure", "inductive"):
                    local_congr_ok = (
                        not has_dr
                        and not is_inst
                        and suf.endswith(".congr_simp")
                        and (
                            suf[: -len(".congr_simp")] in ctor_suf_map.get(p, set())
                            or suf[: -len(".congr_simp")] in struct_fields.get(p, set())
                            or (
                                kind == "structure"
                                and p in struct_fields
                                and not induct_ctors.get(p)
                                and suf == "mk.congr_simp"
                            )
                        )
                    )
                    if (
                        suf in INDUCT_AUX_SUFFIXES
                        or suf in struct_fields.get(p, set())
                        or _is_ctor_aux_suffix(suf, ctor_suf_map.get(p, set()))
                        or local_congr_ok
                        or (not has_dr and SIZEOF_AUX_RE.fullmatch(suf) is not None)
                    ):
                        matched = True
                        break
        if (
            not matched
            and not has_dr
            and not is_inst
            and eq_stem_imp
            and eq_stem_mod != ""
            and eq_stem_mod != target
            and eq_stem_mod in all_imports_set
            and IMPORTED_CONGR_RE.fullmatch(cname)
            and (not cname.endswith(".congr_simp") or eq_stem_is_ctor)
        ):
            matched = True
        require(matched, f"[{target}] Unaccounted non-registry constant in environment: {cname}")

    kernel_mathlib_direct = [m for m in direct_imports if m == "Mathlib" or m.startswith("Mathlib.")]
    kernel_mathlib_transitive = [m for m in all_imports if m == "Mathlib" or m.startswith("Mathlib.")]
    return (
        {
            "module_constants": reported_count,
            "source_private_declarations": 0,
            "compiler_private_constants": compiler_priv_count,
            "axioms": sorted(all_axioms),
            "kernel_direct_imports": direct_imports,
            "kernel_transitive_import_count": len(all_imports),
            "kernel_mathlib_direct_imports": kernel_mathlib_direct,
            "kernel_mathlib_transitive_count": len(kernel_mathlib_transitive),
        },
        induct_ctors,
        struct_fields,
    )


def run_module_audit(
    mod_name: str,
    registry: list[dict[str, str]],
    command: list[str],
    lean_env: dict[str, str],
    work_dir: Path,
    allowed_axioms: frozenset[str],
    packages_dir: Path,
) -> tuple[dict, str, str, list[dict]]:
    audit_path = work_dir / (mod_name.replace(".", "_") + "_Audit.lean")
    audit_src = f"""import Lean
import {mod_name}
open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `{mod_name} | throwError "missing module"
  let mdata := env.header.moduleData[idx.toNat]!
  for imp in mdata.imports do
    IO.println s!"ENV_DIRECT_IMPORT\\t{{imp.module}}"
  for imp in env.header.imports do
    IO.println s!"ENV_AUDIT_HEADER_IMPORT\\t{{imp.module}}"
  for m in env.allImportedModuleNames do
    IO.println s!"ENV_IMPORT\\t{{m}}"
  let mut count : Nat := 0
  for (n, _) in env.constants.map₁.toList do
    if env.getModuleIdxFor? n == some idx then
      count := count + 1
      let axs ← liftCoreM <| Lean.collectAxioms n
      let isInst ← liftCoreM <| Lean.Meta.isInstance n
      let dr ← liftCoreM <| findDeclarationRanges? n
      let eqStemImp := match env.getModuleIdxFor? n.getPrefix with | some pidx => pidx != idx | none => false
      let eqStemMod := match env.getModuleIdxFor? n.getPrefix with | some pidx => if pidx != idx then toString (env.header.moduleNames[pidx.toNat]!) else "" | none => ""
      let eqStemIsCtor := match env.find? n.getPrefix with | some (.ctorInfo _) => true | _ => false
      IO.println s!"ENV_CONST\\t{{n}}\\t{{axs.toList}}\\t{{isInst}}\\t{{dr.isSome}}\\t{{eqStemImp}}\\t{{eqStemMod}}\\t{{eqStemIsCtor}}"
      if let some si := getStructureInfo? env n then
        IO.println s!"ENV_STRUCT\\t{{n}}\\t{{si.fieldNames.toList}}"
      if let some (.inductInfo iv) := env.find? n then
        IO.println s!"ENV_INDUCT\\t{{n}}\\t{{iv.ctors}}"
  IO.println s!"ENV_AUDIT_DONE COUNT={{count}}"
"""
    audit_path.write_text(audit_src, encoding="utf-8")
    proc = subprocess.run(
        [*command, str(audit_path)],
        env=lean_env,
        cwd=str(LEAN_ROOT),
        capture_output=True,
        text=True,
        timeout=TIMEOUT,
    )
    require(proc.returncode == 0, f"Environment audit failed for {mod_name}:\n{proc.stderr}\n{proc.stdout}")

    audit_allowed = frozenset({"propext"}) if mod_name in CORE_ONLY_MODULES else allowed_axioms
    env_summary, induct_ctors, struct_fields = audit_open_ontology_env(
        proc.stdout, registry, target=mod_name, allowed_axioms=audit_allowed
    )

    if mod_name in CORE_ONLY_MODULES:
        require(
            not env_summary["kernel_mathlib_direct_imports"] and env_summary["kernel_mathlib_transitive_count"] == 0,
            f"[{mod_name}] Kernel import audit detected Mathlib in L1 0-axiom module: "
            f"direct={env_summary['kernel_mathlib_direct_imports']}, "
            f"transitive_count={env_summary['kernel_mathlib_transitive_count']}",
        )
    else:
        check_mathlib_whitelist(packages_dir, env_summary["kernel_mathlib_direct_imports"])

    decl_rows: list[dict] = []
    axs_map: dict[str, list[str]] = {}
    authored_axioms: set[str] = set()
    gen_axioms: set[str] = set()
    reg_kinds = {item["name"]: item["kind"] for item in registry}
    reg_names = set(reg_kinds)
    struct_inj_eq_propext: list[str] = []
    for raw_line in proc.stdout.splitlines():
        if raw_line.startswith("ENV_CONST\t"):
            _, cname, raw_axs, raw_inst, raw_dr, _, _, _ = raw_line.split("\t")
            axs = sorted(a.strip() for a in raw_axs.strip("[] ").split(",") if a.strip())
            is_inst = raw_inst == "true"
            has_dr = raw_dr == "true"
            axs_map[cname] = axs
            if cname in reg_names:
                authored_axioms.update(axs)
            else:
                gen_axioms.update(axs)
            if mod_name in CORE_ONLY_MODULES and axs:
                require(
                    cname.endswith(".injEq") and cname not in reg_names and not has_dr and not is_inst,
                    f"[{mod_name}] Authored/unexpected axiom in Core constant {cname}: {axs}",
                )
                stem = cname[: -len(".injEq")]
                is_verified_ctor = any(
                    reg_kinds.get(p) in ("structure", "inductive")
                    and (
                        stem in induct_ctors.get(p, set())
                        or (
                            reg_kinds.get(p) == "structure"
                            and p in struct_fields
                            and not induct_ctors.get(p)
                            and stem == f"{p}.mk"
                        )
                    )
                    for p in reg_kinds
                )
                require(
                    axs == ["propext"] and is_verified_ctor,
                    f"[{mod_name}] Core constant {cname} has axiom(s) {axs} not bound to a verified ENV_INDUCT/ENV_STRUCT constructor",
                )
                struct_inj_eq_propext.append(cname)
    for item in registry:
        cname = item["name"]
        axs = axs_map.get(cname, [])
        if mod_name in CORE_ONLY_MODULES:
            require(axs == [], f"[{mod_name}] Core authored declaration {cname} must have 0 axioms; got {axs}")
        decl_rows.append({"name": cname, "kind": item["kind"], "axioms": axs})

    env_summary["authored_axioms"] = sorted(authored_axioms)
    env_summary["compiler_generated_axioms"] = sorted(gen_axioms)
    env_summary["struct_inj_eq_propext"] = sorted(struct_inj_eq_propext)

    if mod_name in CORE_ONLY_MODULES:
        require(
            env_summary["authored_axioms"] == [],
            f"[{mod_name}] Core authored_axioms must be empty; got {env_summary['authored_axioms']}",
        )
        require(
            set(env_summary["compiler_generated_axioms"]) <= {"propext"},
            f"[{mod_name}] Core compiler_generated_axioms must be subset of {{propext}}; got {env_summary['compiler_generated_axioms']}",
        )
    else:
        require(
            set(env_summary["axioms"]) <= STANDARD_AXIOMS,
            f"[{mod_name}] Disallowed axioms: {env_summary['axioms']}",
        )
    return env_summary, audit_src, proc.stdout, decl_rows


def verify_frozen_core_receipt() -> dict:
    require(FROZEN_CORE_RECEIPT.is_file(), f"Missing frozen core receipt: {FROZEN_CORE_RECEIPT}")
    require(
        FOUNDATION_FREEZE_FILE.is_file(),
        f"Missing foundation freeze manifest (fail-closed): {FOUNDATION_FREEZE_FILE}",
    )
    bv_bytes = FROZEN_CORE_RECEIPT.read_bytes()
    bv = json.loads(bv_bytes.decode("utf-8"))
    require(bv.get("status") == "passed", f"Frozen core receipt status is not 'passed': {bv.get('status')!r}")
    require(
        bv.get("core_compiles_from_prelude") is True,
        f"Frozen core receipt core_compiles_from_prelude is not True: {bv.get('core_compiles_from_prelude')!r}",
    )
    actual_utc = bv.get("utc")
    require(isinstance(actual_utc, str) and bool(actual_utc), f"Frozen core receipt missing utc: {actual_utc!r}")
    actual_sha256 = sha256_bytes(bv_bytes)

    freeze = json.loads(FOUNDATION_FREEZE_FILE.read_text(encoding="utf-8"))
    tier_a: dict | None = None
    for bar in freeze.get("freeze_bar", []):
        if isinstance(bar, dict) and isinstance(bar.get("tier_a"), dict):
            tier_a = bar["tier_a"]
            break
    if tier_a is None and isinstance(freeze.get("tier_a"), dict):
        tier_a = freeze["tier_a"]
    require(
        isinstance(tier_a, dict),
        f"FOUNDATION-FREEZE-v1.json missing tier_a entry: {FOUNDATION_FREEZE_FILE}",
    )
    expected_utc = tier_a.get("expected_core_receipt_utc")
    require(
        isinstance(expected_utc, str) and bool(expected_utc),
        f"FOUNDATION-FREEZE-v1.json missing tier_a.expected_core_receipt_utc: {FOUNDATION_FREEZE_FILE}",
    )
    top_utc = freeze.get("core_receipt_utc")
    if top_utc is not None:
        require(
            top_utc == expected_utc,
            f"FOUNDATION-FREEZE-v1.json core_receipt_utc mismatch: {top_utc!r} != {expected_utc!r}",
        )
    require(
        actual_utc == expected_utc,
        f"Frozen core receipt UTC mismatch: {actual_utc!r} != expected {expected_utc!r} ({FOUNDATION_FREEZE_FILE})",
    )
    manifest_sha = tier_a.get("expected_core_receipt_sha256")
    if manifest_sha is not None:
        require(
            isinstance(manifest_sha, str) and manifest_sha == EXPECTED_FROZEN_CORE_RECEIPT_SHA256,
            f"FOUNDATION-FREEZE-v1.json tier_a.expected_core_receipt_sha256 mismatch: {manifest_sha!r} != {EXPECTED_FROZEN_CORE_RECEIPT_SHA256!r}",
        )
    expected_sha256 = EXPECTED_FROZEN_CORE_RECEIPT_SHA256
    require(
        actual_sha256 == expected_sha256,
        f"Frozen core receipt SHA-256 mismatch: {actual_sha256} != expected {expected_sha256}",
    )

    return {
        "frozen_core_receipt_utc": actual_utc,
        "frozen_core_receipt_expected_utc": expected_utc,
        "frozen_core_receipt_expected_sha256": expected_sha256,
        "frozen_core_receipt_verified": True,
        "frozen_core_receipt_sha256": actual_sha256,
    }


def collect_inherited_receipts(order: list[str], paths: dict[str, Path]) -> list[str]:
    found: set[str] = set()
    if MANIFEST_FILE.is_file():
        manifest = json.loads(MANIFEST_FILE.read_text(encoding="utf-8"))
        by_source = {entry["source"]: entry["receipt"] for entry in manifest.get("modules", [])}
        for mod in order:
            rel = os.path.relpath(paths[mod], LEAN_ROOT)
            if rel in by_source and (LEAN_ROOT / by_source[rel]).is_file():
                found.add(by_source[rel])
    for mod in order:
        if mod.startswith("Becoming.") or mod in ("GenerativeCore", "RelationalRenewal"):
            cand = LEAN_ROOT / "becoming/becoming-verification.json"
            if cand.is_file():
                found.add("becoming/becoming-verification.json")
            break
    return sorted(found)


def layer_role_of(mod_name: str) -> str:
    if mod_name == "OpenOntology.Core":
        return "L1-zero-axiom-core"
    if mod_name == "OpenOntology.ScaleCondensation":
        return "L1-zero-axiom-scale-condensation"
    if mod_name == "OpenOntology.ContinuousCondensation":
        return "L2-continuous-condensation"
    if mod_name == "OpenOntology.OperatorTower":
        return "L3-operator-tower"
    if mod_name == "OpenOntology.CrossLayerCondensation":
        return "L1-L3-periodic-table"
    return "package-root"


def run_verification(with_tampers: bool = False) -> dict:
    command, binary, lean_version = resolve_lean_binary()
    packages_dir, ml_libs = mathlib_paths()
    index = build_module_index()
    order, mathlib_imports = resolve_closure(index, TARGET_MODULE)
    for mod_name in PACKAGE_MODULES:
        require(mod_name in order, f"Package module {mod_name!r} missing from import closure of {TARGET_MODULE}")
    for core_mod in sorted(CORE_ONLY_MODULES):
        _, core_mathlib = resolve_closure(index, core_mod)
        require(
            not core_mathlib,
            f"[{core_mod}] L1 0-axiom module must not import Mathlib (directly or transitively): {core_mathlib}",
        )
    check_mathlib_whitelist(packages_dir, mathlib_imports)

    paths = {name: index[name][0] for name in order}
    sources = {name: paths[name].read_bytes() for name in order}
    pre_sha = {name: sha256_bytes(sources[name]) for name in order}
    registries = scan_package_sources(sources)

    utc = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    out_receipt, out_runs = core.output_paths(RECEIPT_FILE, RETAINED_DIR)
    retained_run_dir = out_runs / utc
    retained_run_dir.mkdir(parents=True, exist_ok=False)

    t_start = time.monotonic()
    lean_steps: list[dict] = []
    module_summaries: list[dict] = []

    try:
        with tempfile.TemporaryDirectory() as td:
            build_dir = Path(td)
            core_lean_env = {**os.environ, "LEAN_PATH": str(build_dir)}
            lp_entries = [str(build_dir)] + [str(p) for p in ml_libs]
            lean_env = {**os.environ, "LEAN_PATH": ":".join(lp_entries)}

            needs_map: dict[str, set[str]] = {}
            order_set = set(order)
            for name in order:
                deps = {dep for dep in core.imports_of(sources[name]) if dep in order_set}
                needs_map[name] = deps

            lean_bin_sha = sha256_file(binary)
            upstream_keys: dict[str, str] = {}
            for name in order:
                dep_keys = [upstream_keys[d] for d in sorted(needs_map[name])]
                upstream_keys[name] = sha256_bytes(json.dumps({
                    "v": 1,
                    "toolchain": TOOLCHAIN,
                    "lean_bin": lean_bin_sha,
                    "mathlib_rev": DEFAULT_MATHLIB_REVISION,
                    "module": name,
                    "source": pre_sha[name],
                    "deps": dep_keys,
                    "isolated": name in CORE_ONLY_MODULES,
                }, sort_keys=True).encode("utf-8"))

            lock = threading.Lock()

            def compile_task(mod_name: str) -> dict:
                src_path = paths[mod_name]
                out_olean = build_dir / (mod_name.replace(".", "/") + ".olean")
                out_olean.parent.mkdir(parents=True, exist_ok=True)
                is_pkg = mod_name in PACKAGE_MODULE_SET
                if not is_pkg:
                    reused = core.reuse(upstream_keys[mod_name], [out_olean], runner="upstream-olean-v1")
                    if reused is not None:
                        step = {
                            "module": mod_name,
                            "seconds": 0.0,
                            "exit": 0,
                            "clean_output": True,
                            "mathlib_isolated": mod_name in CORE_ONLY_MODULES,
                            "reused_from": reused[1],
                        }
                        with lock:
                            lean_steps.append(step)
                        return step
                mod_root = src_path.parents[len(mod_name.split(".")) - 1]
                run_cwd = PACKAGE_DIR if is_pkg else mod_root
                src_arg = (mod_name.replace(".", "/") + ".lean") if is_pkg else str(src_path.relative_to(mod_root))
                task_env = core_lean_env if mod_name in CORE_ONLY_MODULES else lean_env
                t0 = time.monotonic()
                proc = subprocess.run(
                    [*command, "-o", str(out_olean), src_arg],
                    env=task_env,
                    cwd=str(run_cwd),
                    capture_output=True,
                    text=True,
                    timeout=TIMEOUT,
                )
                dt = round(time.monotonic() - t0, 3)
                combined = (proc.stdout + proc.stderr).strip()
                if is_pkg:
                    require(
                        proc.returncode == 0 and combined == "",
                        f"Lean build failed or emitted warnings for {mod_name} (exit={proc.returncode}):\n{combined}",
                    )
                    (retained_run_dir / f"{mod_name}.lean").write_bytes(sources[mod_name])
                    (retained_run_dir / f"{mod_name}.log").write_text("", encoding="utf-8")
                else:
                    require(
                        proc.returncode == 0 and "error:" not in combined and "warning:" not in combined,
                        f"Upstream Lean build failed for {mod_name} (exit={proc.returncode}):\n{combined}",
                    )
                    core.store(
                        upstream_keys[mod_name],
                        [out_olean],
                        "",
                        {"utc": utc, "checker": "open-ontology"},
                        seconds=dt,
                        runner="upstream-olean-v1",
                    )
                step = {
                    "module": mod_name,
                    "seconds": dt,
                    "exit": proc.returncode,
                    "clean_output": True,
                    "mathlib_isolated": mod_name in CORE_ONLY_MODULES,
                }
                with lock:
                    lean_steps.append(step)
                return step

            tasks = {name: (sorted(needs_map[name]), (lambda n=name: compile_task(n))) for name in order}
            core.run_graph(tasks)

            for mod_name in PACKAGE_MODULES:
                reg = registries[mod_name]
                allowed = ZERO_AXIOMS if mod_name in CORE_ONLY_MODULES else STANDARD_AXIOMS
                audit_allowed = frozenset({"propext"}) if mod_name in CORE_ONLY_MODULES else allowed
                audit_env = core_lean_env if mod_name in CORE_ONLY_MODULES else lean_env
                env_summary, audit_src, audit_out, decl_rows = run_module_audit(
                    mod_name, reg, command, audit_env, build_dir, allowed, packages_dir
                )
                stem = mod_name.replace(".", "")
                (retained_run_dir / f"{stem}Audit.lean").write_text(audit_src, encoding="utf-8")
                (retained_run_dir / f"{stem}Audit.log").write_text(audit_out, encoding="utf-8")
                theorems = [r for r in decl_rows if r["kind"] == "theorem"]
                module_summaries.append(
                    {
                        "module": mod_name,
                        "layer_role": layer_role_of(mod_name),
                        "allowed_authored_axioms": sorted(allowed),
                        "allowed_axioms": sorted(audit_allowed),
                        "authored_axioms": env_summary["authored_axioms"],
                        "compiler_generated_axioms": env_summary["compiler_generated_axioms"],
                        "struct_inj_eq_propext": env_summary["struct_inj_eq_propext"],
                        "axioms": env_summary["axioms"],
                        "theorems": len(theorems),
                        "declaration_count": len(decl_rows),
                        "declarations": decl_rows,
                        "environment_audit": env_summary,
                        "kernel_checked": True,
                    }
                )

            tampers_checked = False
            tamper_report: dict | None = None
            if with_tampers:
                require(TAMPER_SCRIPT.is_file(), f"Missing tamper suite: {TAMPER_SCRIPT}")
                if str(PACKAGE_DIR) not in sys.path:
                    sys.path.insert(0, str(PACKAGE_DIR))
                import test_open_ontology_tampers as tamper_suite  # noqa: E402

                raw_report = tamper_suite.run_all_tampers(
                    build_dir=build_dir,
                    lean_command=command,
                    ml_libs=ml_libs,
                )
                if raw_report is not None:
                    require(
                        isinstance(raw_report, dict),
                        f"run_all_tampers must return dict or None; got {type(raw_report).__name__}",
                    )
                    tamper_report = raw_report
                    (retained_run_dir / "tamper-report.json").write_text(
                        json.dumps(tamper_report, indent=2) + "\n",
                        encoding="utf-8",
                    )
                tampers_checked = True
    except Exception as exc:
        failed_receipt = {
            "status": "failed",
            "utc": utc,
            "target_module": TARGET_MODULE,
            "error": str(exc),
        }
        core.publish_receipt(out_receipt, retained_run_dir, failed_receipt)
        raise

    post_sha = {name: sha256_file(paths[name]) for name in order}
    unchanged = post_sha == pre_sha
    require(unchanged, "Source files changed during verification!")
    frozen_core_info = verify_frozen_core_receipt()

    head_proc = subprocess.run(["git", "rev-parse", "HEAD"], cwd=str(LEAN_ROOT), capture_output=True, text=True)
    source_commit = head_proc.stdout.strip() if head_proc.returncode == 0 else ""

    checker_path = Path(__file__).resolve()
    (retained_run_dir / checker_path.name).write_bytes(checker_path.read_bytes())
    if TAMPER_SCRIPT.is_file():
        (retained_run_dir / TAMPER_SCRIPT.name).write_bytes(TAMPER_SCRIPT.read_bytes())
    (retained_run_dir / "version.log").write_text(lean_version + "\n", encoding="utf-8")

    artifact_sha = {
        p.name: sha256_file(p)
        for p in sorted(retained_run_dir.iterdir())
        if p.is_file()
    }

    retained_label = (
        str(retained_run_dir.relative_to(PACKAGE_DIR))
        if PACKAGE_DIR in retained_run_dir.parents
        else str(retained_run_dir)
    )
    receipt = {
        "status": "passed",
        "utc": utc,
        "toolchain": TOOLCHAIN,
        "mathlib_revision": DEFAULT_MATHLIB_REVISION,
        "python_optimize": bool(sys.flags.optimize),
        "retained_run": retained_label,
        "target_module": TARGET_MODULE,
        "bridge_module": BRIDGE_MODULE,
        "package_modules": list(PACKAGE_MODULES),
        "compile_order": order,
        "source_paths": {name: os.path.relpath(paths[name], LEAN_ROOT) for name in order},
        "source_sha256": pre_sha,
        "checker_sha256": sha256_file(checker_path),
        "tamper_script_sha256": sha256_file(TAMPER_SCRIPT) if TAMPER_SCRIPT.is_file() else None,
        "frozen_core_receipt_utc": frozen_core_info["frozen_core_receipt_utc"],
        "frozen_core_receipt_expected_utc": frozen_core_info["frozen_core_receipt_expected_utc"],
        "frozen_core_receipt_expected_sha256": frozen_core_info["frozen_core_receipt_expected_sha256"],
        "frozen_core_receipt_verified": frozen_core_info["frozen_core_receipt_verified"],
        "frozen_core_receipt_sha256": frozen_core_info["frozen_core_receipt_sha256"],
        "source_commit": source_commit,
        "scope": "L1-L3-constructive (Core & ScaleCondensation strictly 0 authored axioms, Mathlib-isolated compile & kernel import audit; ContinuousCondensation/OperatorTower/CrossLayerCondensation standard Mathlib axioms)",
        "lean_steps": sorted(lean_steps, key=lambda s: order.index(s["module"])),
        "inherited_receipts": collect_inherited_receipts(order, paths),
        "mathlib_imports": mathlib_imports,
        "lean_binary_sha256": sha256_file(binary),
        "lean_version": lean_version,
        "source_unchanged_during_check": unchanged,
        "modules": module_summaries,
        "tampers_checked": tampers_checked,
        "tamper_report": tamper_report,
        "elapsed_seconds": round(time.monotonic() - t_start, 3),
        "artifact_sha256": artifact_sha,
    }
    core.publish_receipt(out_receipt, retained_run_dir, receipt)
    return receipt


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--with-tampers",
        action="store_true",
        help="Also run the negative semantic tamper checks in test_open_ontology_tampers.py.",
    )
    args = parser.parse_args()
    receipt = run_verification(with_tampers=args.with_tampers)
    core_row = receipt["modules"][0]
    summary = {
        "status": receipt["status"],
        "utc": receipt["utc"],
        "target_module": receipt["target_module"],
        "core_theorems": core_row["theorems"],
        "core_authored_axioms": core_row["authored_axioms"],
        "core_axioms": core_row["axioms"],
        "l1_zero_axiom_theorems": sum(m["theorems"] for m in receipt["modules"] if m["module"] in CORE_ONLY_MODULES),
        "l1_authored_axioms": sorted(
            {ax for m in receipt["modules"] if m["module"] in CORE_ONLY_MODULES for ax in m["authored_axioms"]}
        ),
        "l1_generated_injEq_axioms": sorted(
            {ax for m in receipt["modules"] if m["module"] in CORE_ONLY_MODULES for ax in m["compiler_generated_axioms"]}
        ),
        "total_theorems": sum(m["theorems"] for m in receipt["modules"]),
        "total_declarations": sum(len(m["declarations"]) for m in receipt["modules"]),
        "tampers_checked": receipt["tampers_checked"],
        "frozen_core_receipt_utc": receipt["frozen_core_receipt_utc"],
        "frozen_core_receipt_verified": receipt["frozen_core_receipt_verified"],
        "frozen_core_receipt_sha256": receipt["frozen_core_receipt_sha256"],
        "elapsed_seconds": receipt["elapsed_seconds"],
    }
    print(json.dumps(summary))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
