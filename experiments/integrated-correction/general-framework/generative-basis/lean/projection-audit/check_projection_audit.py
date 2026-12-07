#!/usr/bin/env python3
"""Verify the 0-axiom Init-only `ProjectionAudit` Lean 4 package (Row PRC3).

Strictly `-O`-safe (zero `assert` statements; runtime `require(...)`).
Enforces without modifying shared `module_checker.py`:
- Strict import allowlist across all 5 `ProjectionAudit*` modules (zero `Mathlib`, zero `Lean`,
  zero `OperationalSpace`, zero `DaoliDSL`, zero `Std` direct imports; only `ProjectionAudit.*`,
  `Becoming.Kernel.*`, `Becoming.FinitePrefixFirewall`, and
  `ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture`).
- Strictly `0` axioms (`[]` — not even `propext`, `Quot.sound`, or `Classical.choice`) on every
  audited declaration AND every kernel environment constant across ALL 5 modules
  (`ProjectionAudit.Core`, `ProjectionAudit.SeamAndTurn`, `ProjectionAudit.TwoProjections`,
  `ProjectionAudit.Instances`, `ProjectionAudit`), stored in `per_module_environment_audit`.
- Zero metaprogramming/escape tokens (`macro`, `syntax`, `elab`, `run_cmd`, `initialize`, `partial`,
  `unsafe`, `sorry`, `axiom`, `private`, unnamed `instance`).
- Emits `projection-audit-verification.json` carrying all 5 standard receipt fields (`status`,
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

TARGET = "ProjectionAudit"
SOURCE_FILES = (
    HERE / "ProjectionAudit" / "Core.lean",
    HERE / "ProjectionAudit" / "SeamAndTurn.lean",
    HERE / "ProjectionAudit" / "TwoProjections.lean",
    HERE / "ProjectionAudit" / "Instances.lean",
    HERE / "ProjectionAudit.lean",
)
PACKAGE_MODULES = tuple(
    ".".join(path.relative_to(HERE).with_suffix("").parts) for path in SOURCE_FILES
)
ALLOWED_IMPORTS = frozenset({
    "Becoming.Kernel.Modal",
    "Becoming.Kernel.DissipativeOpen",
    "Becoming.Kernel.Enriched",
    "Becoming.Kernel.Diagonal",
    "Becoming.FinitePrefixFirewall",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture",
    "ProjectionAudit.Core",
    "ProjectionAudit.SeamAndTurn",
    "ProjectionAudit.TwoProjections",
    "ProjectionAudit.Instances",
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


def audit_source_hygiene(src_path: Path) -> None:
    text = src_path.read_text(encoding="utf-8")
    code = mc.strict_code_only(text)
    bad = EXTRA_DISALLOWED.search(code)
    mc.require(bad is None, f"Disallowed meta/escape token in {src_path.name}: {bad.group(0) if bad else ''}")
    for lineno, line in enumerate(code.splitlines(), 1):
        stripped = line.strip()
        if stripped.startswith("import ") or " import " in f" {stripped}":
            m = IMPORT_RE.match(line)
            mc.require(m is not None, f"Malformed import at {src_path.name}:{lineno}: {line}")
            imp = m.group(1)
            mc.require(
                imp in ALLOWED_IMPORTS,
                f"Import not in 0-axiom allowlist at {src_path.name}:{lineno}: {imp}",
            )


def _run_per_module_env_audit(receipt: dict) -> dict[str, dict]:
    """Enumerate and strictly 0-axiom-audit every kernel constant in all 5 package modules."""
    lean_bin = os.environ.get("LEAN") or (str(mc.DEFAULT_LEAN) if mc.DEFAULT_LEAN.is_file() else shutil.which("lean"))
    mc.require(bool(lean_bin), "Lean binary not found for per-module environment audit")
    build_lib = mc.resolve_common_lean_root() / ".lake" / "build" / "lib" / "lean"
    per_module: dict[str, dict] = {}
    registries: dict[str, list[dict[str, str]]] = {
        mod_name: mc.strict_scan(path.read_text(encoding="utf-8"), target=mod_name)
        for mod_name, path in zip(PACKAGE_MODULES, SOURCE_FILES)
    }

    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        lean_path = f"{work}:{build_lib}" if build_lib.is_dir() else str(work)
        env = dict(os.environ, LEAN_PATH=lean_path)

        # Compile the 5 ProjectionAudit modules cleanly into `work` (reusing prebuilt `.lake/build/lib/lean`).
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

        # Audit each of the 5 package modules individually against its own module index.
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


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description="Verify ProjectionAudit Lean 4 package.")
    parser.add_argument("--with-tampers", action="store_true", help="Also run sibling tampers.json suite.")
    args = parser.parse_args(argv if argv is not None else sys.argv[1:])
    for path in SOURCE_FILES:
        mc.require(path.is_file(), f"Missing ProjectionAudit source file: {path}")
        audit_source_hygiene(path)

    receipt_path = HERE / "projection-audit-verification.json"
    mc.run_module_check(
        target=TARGET,
        here=HERE,
        receipt_path=receipt_path,
        retained_dir=HERE / "projection-audit-checks",
        scope=(
            "0-axiom Init-only ProjectionAudit package (Row PRC3): fiber-split situationality, "
            "constructive dropped-coordinate localization, premise ablation, discourse turn/seam "
            "composition, two-projection Ker(pi_lang) vs Ker(pi_model) Firewall 1 attribution, "
            "and 3-way situationality taxonomy with concrete K1/K7/K2+F2 witnesses."
        ),
        caller_file=Path(__file__),
        mathlib=False,
        allowed_axioms=mc.ZERO_AXIOMS,
        layer="L1-L3-constructive",
        package="BecomingConstructive",
        required_declarations=("ProjectionAudit.projection_audit_master_witnesses",),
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
    receipt_path.write_text(json.dumps(receipt, indent=2, sort_keys=False) + "\n", encoding="utf-8")
    print(json.dumps({
        "per_module_environment_modules": len(per_module),
        "per_module_environment_total_constants": receipt["per_module_environment_total_constants"],
        "per_module_axioms": sorted({a for e in per_module.values() for a in e["axioms"]}),
    }))


if __name__ == "__main__":
    main()
