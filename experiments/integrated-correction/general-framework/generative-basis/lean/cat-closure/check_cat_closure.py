#!/usr/bin/env python3
"""Verify the 0-axiom Init-only `CatClosure` Lean 4 package (Row FPC4).

Strictly `-O`-safe (zero `assert` statements; runtime `mc.require(...)`).
Enforces without modifying shared `module_checker.py` or `lakefile.toml`:
- Strict import allowlist across all 5 `CatClosure*` modules:
  * Skeleton modules (`CatClosure.Fibration`, `CatClosure.SheafGluing`,
    `CatClosure.PassThroughLens`) may import ONLY `Becoming.Kernel.Modal`.
  * `CatClosure.Bridges` may import ONLY the 3 skeleton modules and the 9
    0-axiom `Init`-only repo bridge targets (`Becoming.{Context,Gluing,LinearGluing,
    OplaxHistory,SeamLoop,OpenComposition,PassThroughDiscovery}`,
    `OpenOntology.Core`, `OpenConcern.Core`).
  * `CatClosure` may import ONLY `CatClosure.{Fibration,SheafGluing,PassThroughLens,Bridges}`.
  * Zero `Mathlib`, zero `Lean`, zero `OperationalSpace`, zero `Std` imports.
- Strictly `0` axioms (`[]` — not even `propext`, `Classical.choice`, or `Quot.sound`)
  on EVERY audited declaration AND EVERY kernel environment constant across ALL 5 modules,
  stored in `per_module_environment_audit`.
- Zero metaprogramming/escape tokens (`macro`, `syntax`, `elab`, `run_cmd`, `initialize`,
  `partial`, `unsafe`, `sorry`, `admit`, `axiom`, `opaque`, `private`, unnamed `instance`).
- Emits `cat-closure-verification.json` carrying all 5 standard receipt fields (`status`,
  `toolchain`, `utc`, `source_paths`, `source_sha256`) plus `per_module_environment_audit`.
"""
from __future__ import annotations

import argparse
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
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402

TARGET = "CatClosure"
SOURCE_FILES = (
    HERE / "CatClosure" / "Fibration.lean",
    HERE / "CatClosure" / "SheafGluing.lean",
    HERE / "CatClosure" / "PassThroughLens.lean",
    HERE / "CatClosure" / "Bridges.lean",
    HERE / "CatClosure.lean",
)
PACKAGE_MODULES = tuple(
    ".".join(path.relative_to(HERE).with_suffix("").parts) for path in SOURCE_FILES
)
SKELETON_MODULES = frozenset({
    "CatClosure.Fibration",
    "CatClosure.SheafGluing",
    "CatClosure.PassThroughLens",
})
SKELETON_ALLOWED_IMPORTS = frozenset({
    "Becoming.Kernel.Modal",
})
BRIDGES_ALLOWED_IMPORTS = frozenset({
    "CatClosure.Fibration",
    "CatClosure.SheafGluing",
    "CatClosure.PassThroughLens",
    "Becoming.Context",
    "Becoming.Gluing",
    "Becoming.LinearGluing",
    "Becoming.OplaxHistory",
    "Becoming.SeamLoop",
    "Becoming.OpenComposition",
    "Becoming.PassThroughDiscovery",
    "OpenOntology.Core",
    "OpenConcern.Core",
})
ROOT_ALLOWED_IMPORTS = frozenset({
    "CatClosure.Fibration",
    "CatClosure.SheafGluing",
    "CatClosure.PassThroughLens",
    "CatClosure.Bridges",
})
IMPORT_RE = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+([A-Za-z0-9_.]+)\s*$")
EXTRA_DISALLOWED = re.compile(
    r"\b(?:macro|macro_rules|syntax|declare_syntax_cat|elab|elab_rules|run_cmd|run_meta|"
    r"initialize|builtin_initialize|partial|app_unexpander|infix|infixl|infixr|prefix|postfix)\b"
)
ENV_CONST_RE = re.compile(
    r"^ENV_CONST\t([^\t\n]+)\t\[([^\]]*)\]\t(true|false)\t(true|false)\t(true|false)$",
    re.M,
)


def allowed_imports_for(mod_name: str) -> frozenset[str]:
    if mod_name in SKELETON_MODULES:
        return SKELETON_ALLOWED_IMPORTS
    if mod_name == "CatClosure.Bridges":
        return BRIDGES_ALLOWED_IMPORTS
    if mod_name == "CatClosure":
        return ROOT_ALLOWED_IMPORTS
    return SKELETON_ALLOWED_IMPORTS


def audit_source_hygiene(src_path: Path, mod_name: str = "CatClosure.Fibration") -> None:
    text = src_path.read_text(encoding="utf-8")
    code = mc.strict_code_only(text)
    bad = EXTRA_DISALLOWED.search(code)
    mc.require(bad is None, f"Disallowed meta/escape token in {src_path.name}: {bad.group(0) if bad else ''}")
    allowed = allowed_imports_for(mod_name)
    for lineno, line in enumerate(code.splitlines(), 1):
        stripped = line.strip()
        if stripped.startswith("import ") or " import " in f" {stripped}":
            m = IMPORT_RE.match(line)
            mc.require(m is not None, f"Malformed import at {src_path.name}:{lineno}: {line}")
            imp = m.group(1)
            mc.require(
                imp in allowed,
                f"Import not in 0-axiom allowlist for {mod_name} at {src_path.name}:{lineno}: {imp}",
            )


def _run_per_module_env_audit(receipt: dict) -> dict[str, dict]:
    """Enumerate and strictly 0-axiom-audit every kernel constant in all 5 CatClosure modules."""
    lean_bin = os.environ.get("LEAN") or (str(mc.DEFAULT_LEAN) if mc.DEFAULT_LEAN.is_file() else shutil.which("lean"))
    mc.require(bool(lean_bin), "Lean binary not found for per-module environment audit")
    build_lib = LEAN_ROOT / ".lake" / "build" / "lib" / "lean"
    per_module: dict[str, dict] = {}
    registries: dict[str, list[dict[str, str]]] = {
        mod_name: mc.strict_scan(path.read_text(encoding="utf-8"), target=mod_name)
        for mod_name, path in zip(PACKAGE_MODULES, SOURCE_FILES)
    }

    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        lean_path = f"{work}:{build_lib}" if build_lib.is_dir() else str(work)
        env = dict(os.environ, LEAN_PATH=lean_path, LEAN_NUM_THREADS=os.environ.get("LEAN_NUM_THREADS", "2"))

        compile_order = (
            list(PACKAGE_MODULES)
            if build_lib.is_dir()
            else list(receipt["compile_order"])
        )
        for mod in compile_order:
            rel_lean = Path(*mod.split(".")).with_suffix(".lean")
            (work / rel_lean).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(LEAN_ROOT / receipt["source_paths"][mod], work / rel_lean)
            proc = subprocess.run(
                [str(lean_bin), "-o", str(rel_lean.with_suffix(".olean")), str(rel_lean)],
                cwd=work,
                env=env,
                text=True,
                capture_output=True,
                check=False,
            )
            mc.require(proc.returncode == 0, f"Lean compile failed for {mod}: {proc.stdout}\n{proc.stderr}")

        for mod in PACKAGE_MODULES:
            driver_src = (
                f"import Lean\nimport {mod}\nopen Lean Elab Command\n\n"
                f"#eval show CommandElabM Unit from do\n"
                f"  let env ← getEnv\n"
                f"  let some idx := env.getModuleIdx? `{mod} | throwError \"missing module\"\n"
                f"  let mut count : Nat := 0\n"
                f"  for (n, _) in env.constants.map₁.toList do\n"
                f"    if env.getModuleIdxFor? n == some idx then\n"
                f"      count := count + 1\n"
                f"      let axs ← liftCoreM <| Lean.collectAxioms n\n"
                f"      let isInst ← liftCoreM <| Lean.Meta.isInstance n\n"
                f"      let dr ← liftCoreM <| findDeclarationRanges? n\n"
                f"      let eqStemImp := match env.getModuleIdxFor? n.getPrefix with | some pidx => pidx != idx | none => false\n"
                f"      IO.println s!\"ENV_CONST\\t{{n}}\\t{{axs.toList}}\\t{{isInst}}\\t{{dr.isSome}}\\t{{eqStemImp}}\"\n"
                f"      if let some si := getStructureInfo? env n then\n"
                f"        IO.println s!\"ENV_STRUCT\\t{{n}}\\t{{si.fieldNames.toList}}\"\n"
                f"  IO.println s!\"ENV_AUDIT_DONE COUNT={{count}}\"\n"
            )
            driver = work / (mod.replace(".", "_") + "_EnvAudit.lean")
            driver.write_text(driver_src, encoding="utf-8")
            proc = subprocess.run(
                [str(lean_bin), str(driver)],
                cwd=work,
                env=env,
                text=True,
                capture_output=True,
                check=False,
            )
            mc.require(proc.returncode == 0, f"EnvAudit failed for {mod}: {proc.stdout}\n{proc.stderr}")
            summary = mc.audit_environment(
                proc.stdout,
                registries[mod],
                target=mod,
                allowed_axioms=mc.ZERO_AXIOMS,
            )
            constant_axioms: dict[str, list[str]] = {}
            for m in ENV_CONST_RE.finditer(proc.stdout):
                cname = m.group(1).strip()
                axs = sorted(a.strip() for a in m.group(2).split(",") if a.strip())
                mc.require(axs == [], f"Non-empty axioms on {mod} constant {cname}: {axs}")
                constant_axioms[cname] = axs
            mc.require(
                len(constant_axioms) == summary["module_constants"] and summary["module_constants"] > 0,
                f"Constant count mismatch in {mod}: {len(constant_axioms)} vs {summary['module_constants']}",
            )
            summary["constant_axioms"] = constant_axioms
            per_module[mod] = summary

    return per_module


def verify_existing_receipt(receipt_path: Path) -> None:
    """Re-verify source hygiene, exact SHA-256 hashes, and 0-axiom receipt integrity without rewriting."""
    mc.require(receipt_path.is_file(), f"Missing receipt for --check-only: {receipt_path}")
    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    for key in ("status", "toolchain", "utc", "source_paths", "source_sha256", "per_module_environment_audit"):
        mc.require(key in receipt, f"Missing required receipt key: {key}")
    mc.require(receipt["status"] == "passed", f"Receipt status not passed: {receipt['status']}")
    mc.require(receipt["toolchain"] == mc.TOOLCHAIN, f"Toolchain mismatch: {receipt['toolchain']}")
    mc.require(receipt["environment_audit"]["axioms"] == [], f"Non-empty root axioms: {receipt['environment_audit']['axioms']}")
    for mod_name, path in zip(PACKAGE_MODULES, SOURCE_FILES):
        mc.require(path.is_file(), f"Missing CatClosure source file: {path}")
        audit_source_hygiene(path, mod_name=mod_name)
        live_sha = mc.core.audit_support.digest(path.read_bytes())
        rec_sha = receipt["source_sha256"].get(mod_name)
        mc.require(live_sha == rec_sha, f"Source SHA-256 drift for {mod_name}: {live_sha} != {rec_sha}")
    audits = receipt["per_module_environment_audit"]
    mc.require(set(audits) == set(PACKAGE_MODULES), f"Audit module set mismatch: {sorted(audits)}")
    for mod_name, audit in audits.items():
        mc.require(audit["axioms"] == [], f"Non-empty axioms in {mod_name}: {audit['axioms']}")
        mc.require(audit["module_constants"] > 0, f"Zero constants audited in {mod_name}")
        for cname, axs in audit["constant_axioms"].items():
            mc.require(axs == [], f"Non-empty axioms on {mod_name}.{cname}: {axs}")
    print(json.dumps({
        "check_only": True,
        "status": receipt["status"],
        "utc": receipt["utc"],
        "per_module_environment_modules": len(audits),
        "per_module_environment_total_constants": receipt["per_module_environment_total_constants"],
        "axioms": [],
    }))


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description="Verify CatClosure Lean 4 package.")
    parser.add_argument("--check-only", action="store_true", help="Re-verify receipt without recompiling.")
    parser.add_argument("--with-tampers", action="store_true", help="Also run sibling tampers.json suite.")
    args = parser.parse_args(argv if argv is not None else sys.argv[1:])
    receipt_path = HERE / "cat-closure-verification.json"
    if args.check_only:
        verify_existing_receipt(receipt_path)
        return

    for mod_name, path in zip(PACKAGE_MODULES, SOURCE_FILES):
        mc.require(path.is_file(), f"Missing CatClosure source file: {path}")
        audit_source_hygiene(path, mod_name=mod_name)

    mc.run_module_check(
        target=TARGET,
        here=HERE,
        receipt_path=receipt_path,
        retained_dir=HERE / "cat-closure-checks",
        scope=(
            "0-axiom Init-only CatClosure package (Row FPC4): minimal 3-piece categorical "
            "unification skeleton (Fibration / Indexed Context Pullback + FPC1 FiberOperator "
            "interface, Sheaf / Gluing Obstruction, Bidirectional Causal Pass-Through Lens) "
            "with explicit instance bridges to 10 existing repo modules, sharp impossibility "
            "walls, and Firewall 2 (ParamIndep / not_entails)."
        ),
        caller_file=Path(__file__),
        mathlib=False,
        allowed_axioms=mc.ZERO_AXIOMS,
        layer="L1-L3-constructive",
        package="BecomingConstructive",
        required_declarations=(
            "CatClosure.catClosure_firewall2_not_entails",
            "CatClosure.catClosure_master_closure",
        ),
        strict_env_audit=True,
        allow_unreceipted_deps=True,
        tampers_file=HERE / "tampers.json",
        with_tampers=args.with_tampers,
    )

    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    mc.require(receipt.get("status") == "passed", "Base module_checker receipt did not pass")
    per_module = _run_per_module_env_audit(receipt)
    receipt["per_module_environment_audit"] = per_module
    receipt["per_module_environment_total_constants"] = sum(
        entry["module_constants"] for entry in per_module.values()
    )
    receipt["python_optimize"] = not __debug__
    receipt_path.write_text(json.dumps(receipt, indent=2, sort_keys=False) + "\n", encoding="utf-8")
    print(json.dumps({
        "per_module_environment_modules": len(per_module),
        "per_module_environment_total_constants": receipt["per_module_environment_total_constants"],
        "per_module_axioms": sorted({a for e in per_module.values() for a in e["axioms"]}),
        "python_optimize": receipt["python_optimize"],
    }))


if __name__ == "__main__":
    main()
