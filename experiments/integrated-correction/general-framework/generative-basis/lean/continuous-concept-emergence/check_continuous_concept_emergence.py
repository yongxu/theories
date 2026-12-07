#!/usr/bin/env python3
"""Verify the `ContinuousConceptEmergence` Lean 4 bridge package (Row CCE1 — Wave B1).

Strictly `-O`-safe (zero `assert` statements; runtime `mc.require(...)`).
Enforces without modifying `lakefile.toml`, `lean-architecture.json`, or `module_checker.py`:
- Strict L1/L2 import allowlists:
  * L1 (`ContinuousConceptEmergence.StageBoundaryCore`): ZERO Mathlib, ZERO `Lean`,
    ZERO `EndogenousDiscovery`, ZERO `FiniteProbKrylov`, ZERO L3 imports; strictly
    `Becoming.Kernel.*`, `Becoming.EvaluativeIndependence`, `Becoming.PremiseRecognition`.
  * L2 (`ContinuousConceptEmergence.{NonlinearSpectralBridge,PassThroughBoundary}`):
    legal upstream L1/L2 modules only (`ContinuousConceptEmergence.StageBoundaryCore`,
    `RealDynamics.FrobeniusResidual`, `RealDynamics.OperationalDichotomy`,
    `ConstructiveSynthesis.VilleSupermartingale`, `Mathlib.Tactic`); ZERO L3, ZERO
    deprecated compat aliases (`FiniteProbKrylov`, `ObservationalFidelity`, `PassThrough`),
    ZERO `EndogenousDiscovery` imports.
  * Root (`ContinuousConceptEmergence`): import-only root re-exporting all 3 submodules.
- Strict Firewall 1 (`验 ⊭`) & Firewall 2 (`独 ⊭`) structural signature audit.
- Zero metaprogramming/escape tokens (`sorry`, `admit`, `axiom`, `opaque`, `partial`, `unsafe`,
  `private`, `lemma`, `class`, unnamed `instance`, `macro`, `syntax`, `elab`, `native_decide`,
  `implemented_by`, `debug.skipKernelTC`), zero `MARKET_WORDS` in declarations, zero path leaks.
- Full Lean 4 kernel environment axiom audit (`l1_axioms: []`, `l2_axioms ⊆ Std 3`) for Slot 11,
  plus `--scan-only` (`EXACT_LEAN=0`) and `--check-only` modes.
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

TARGET = "ContinuousConceptEmergence"
L1_MODULES = (
    "ContinuousConceptEmergence.StageBoundaryCore",
)
L2_MODULES = (
    "ContinuousConceptEmergence.NonlinearSpectralBridge",
    "ContinuousConceptEmergence.PassThroughBoundary",
)
ROOT_MODULE = "ContinuousConceptEmergence"
PACKAGE_MODULES = L1_MODULES + L2_MODULES + (ROOT_MODULE,)

SOURCE_MAP = {
    "ContinuousConceptEmergence.StageBoundaryCore": HERE / "ContinuousConceptEmergence" / "StageBoundaryCore.lean",
    "ContinuousConceptEmergence.NonlinearSpectralBridge": HERE / "ContinuousConceptEmergence" / "NonlinearSpectralBridge.lean",
    "ContinuousConceptEmergence.PassThroughBoundary": HERE / "ContinuousConceptEmergence" / "PassThroughBoundary.lean",
    "ContinuousConceptEmergence": HERE / "ContinuousConceptEmergence.lean",
}

L1_ALLOWED_IMPORTS = frozenset({
    "Becoming.Kernel.Modal",
    "Becoming.Kernel.DissipativeOpen",
    "Becoming.Kernel.Enriched",
    "Becoming.Kernel.Diagonal",
    "Becoming.Kernel.FiniteCounting",
    "Becoming.Kernel.PredicateIteration",
    "Becoming.EvaluativeIndependence",
    "Becoming.PremiseRecognition",
})

L2_ALLOWED_IMPORTS = frozenset({
    "ContinuousConceptEmergence.StageBoundaryCore",
    "RealDynamics.FrobeniusResidual",
    "RealDynamics.OperationalDichotomy",
    "ConstructiveSynthesis.VilleSupermartingale",
    "Mathlib.Tactic",
})

ROOT_ALLOWED_IMPORTS = frozenset(L1_MODULES + L2_MODULES)

REQUIRED_DECLARATIONS = (
    # L1 StageBoundaryCore (0-axiom Init-only)
    "ContinuousConceptEmergence.StageBoundaryCore.HistorySplitBridge",
    "ContinuousConceptEmergence.StageBoundaryCore.ContinuousSignalMonitor",
    "ContinuousConceptEmergence.StageBoundaryCore.inducedCoord_refines_raw",
    "ContinuousConceptEmergence.StageBoundaryCore.inducedCoord_cons_refines",
    "ContinuousConceptEmergence.StageBoundaryCore.splitting_suffix_refutes_raw_closed_cert",
    "ContinuousConceptEmergence.StageBoundaryCore.historySplit_separates_hidden_bit",
    "ContinuousConceptEmergence.StageBoundaryCore.order_widening_separates_blind_summary",
    "ContinuousConceptEmergence.StageBoundaryCore.finite_prefix_never_certifies_eternal_emergence",
    "ContinuousConceptEmergence.StageBoundaryCore.delayed_collapse_never_certified_by_finite_logs",
    "ContinuousConceptEmergence.StageBoundaryCore.transient_vs_terminal_pareto_incomparable",
    "ContinuousConceptEmergence.StageBoundaryCore.continuous_emergence_evaluative_independence",
    "ContinuousConceptEmergence.StageBoundaryCore.transient_terminal_preference_not_entailed",
    # L2 NonlinearSpectralBridge (Stage 0)
    "ContinuousConceptEmergence.NonlinearSpectralBridge.expectScalar_eq_zero_of_odd",
    "ContinuousConceptEmergence.NonlinearSpectralBridge.even_interaction_first_order_blind",
    "ContinuousConceptEmergence.NonlinearSpectralBridge.bilinear_first_order_blind",
    "ContinuousConceptEmergence.NonlinearSpectralBridge.odd_interaction_second_order_stein_blind",
    "ContinuousConceptEmergence.NonlinearSpectralBridge.cubic_second_order_stein_blind",
    "ContinuousConceptEmergence.NonlinearSpectralBridge.wPlusMinus_orthonormal",
    "ContinuousConceptEmergence.NonlinearSpectralBridge.steinRank2Op_eq_bilinear_symm",
    "ContinuousConceptEmergence.NonlinearSpectralBridge.quadConcept_recovers_bilinear",
    "ContinuousConceptEmergence.NonlinearSpectralBridge.frobSqNorm_steinRank2Op",
    "ContinuousConceptEmergence.NonlinearSpectralBridge.steinRank2Op_spectral_eigengap",
    "ContinuousConceptEmergence.NonlinearSpectralBridge.steinRank2Op_orthogonal_invariant",
    "ContinuousConceptEmergence.NonlinearSpectralBridge.rademacher3_stage0_separation_and_degree3_wall",
    "ContinuousConceptEmergence.NonlinearSpectralBridge.ville_null_false_birth_ceiling",
    "ContinuousConceptEmergence.NonlinearSpectralBridge.subthreshold_birth_does_not_entail_survival",
    "ContinuousConceptEmergence.NonlinearSpectralBridge.w_subthreshold_snr_birth_without_survival_witness",
    # L2 PassThroughBoundary (Stage 1)
    "ContinuousConceptEmergence.PassThroughBoundary.weight_decay_passthrough_shrinkage",
    "ContinuousConceptEmergence.PassThroughBoundary.passthrough_floor_vs_severing_dichotomy",
    "ContinuousConceptEmergence.PassThroughBoundary.anchor_lock_exact_retention",
    "ContinuousConceptEmergence.PassThroughBoundary.subcadence_emergence_wall",
    "ContinuousConceptEmergence.PassThroughBoundary.pareto_incomparable_scalarization_reversal",
    "ContinuousConceptEmergence.PassThroughBoundary.tc1_stage1_h2_honest_defeat_separation",
    "ContinuousConceptEmergence.PassThroughBoundary.passthrough_tradeoff_evaluative_independence",
)

IMPORT_RE = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+([A-Za-z0-9_.]+)\s*$")
EXTRA_DISALLOWED = re.compile(
    r"\b(?:lemma|class|macro|macro_rules|syntax|declare_syntax_cat|elab|elab_rules|run_cmd|run_meta|"
    r"initialize|builtin_initialize|partial|app_unexpander|infix|infixl|infixr|prefix|postfix)\b"
)
ENV_CONST_RE = re.compile(
    r"^ENV_CONST\t([^\t\n]+)\t\[([^\]]*)\]\t(true|false)\t(true|false)\t(true|false)$",
    re.M,
)
PATH_LEAK = "/" + "Users" + "/"


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def audit_firewall_signatures(mod: str, code: str) -> None:
    """Verify Firewall 1 (`验 ⊭`) and Firewall 2 (`独 ⊭`) signatures in `StageBoundaryCore`."""
    if mod != "ContinuousConceptEmergence.StageBoundaryCore":
        return
    mc.require(
        "import Becoming.EvaluativeIndependence" in code,
        "Firewall-2 violation: StageBoundaryCore must import Becoming.EvaluativeIndependence",
    )
    mc.require(
        "import Becoming.PremiseRecognition" in code,
        "Firewall-1 violation: StageBoundaryCore must import Becoming.PremiseRecognition",
    )
    mc.require(
        re.search(
            r"theorem\s+continuous_emergence_evaluative_independence[\s\S]*?"
            r"∀\s+d\s+v\s+v',\s*law\s+d\s+v\s*→\s*law\s+d\s+v'[\s\S]*?"
            r"Independent\s+law\s*∧\s*¬\s*\(∀\s+d'\s+v',\s*law\s+d'\s+v'\s*→\s*Target\s+d'\s+v'\)",
            code,
        ) is not None,
        "Firewall-2 smuggling detected: continuous_emergence_evaluative_independence lost parameter-independence or non-entailment signature",
    )
    mc.require(
        re.search(
            r"theorem\s+finite_prefix_never_certifies_eternal_emergence[\s\S]*?"
            r"Becoming\.Undecided\.Value\.u[\s\S]*?≠\s*\n?\s*Becoming\.Undecided\.Value\.t",
            code,
        ) is not None,
        "Firewall-1 smuggling detected: finite_prefix_never_certifies_eternal_emergence lost .u / ≠ .t non-certification signature",
    )


def audit_no_bare_asserts(py_path: Path) -> None:
    """Ensure checker script contains zero `assert` statements (strict `-O` safety)."""
    tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
    for node in ast.walk(tree):
        mc.require(
            not isinstance(node, ast.Assert),
            f"Disallowed bare assert statement in {py_path.name}:{getattr(node, 'lineno', 0)}",
        )


def audit_source_hygiene(mod: str, src_path: Path) -> list[dict[str, str]]:
    """Enforce source hygiene, strict import allowlists, Firewall signatures, and return declarations."""
    text = src_path.read_text(encoding="utf-8")
    mc.require(PATH_LEAK not in text, f"Absolute user path literal found in {mod}: {src_path.name}")
    code = mc.strict_code_only(text)
    bad = EXTRA_DISALLOWED.search(code)
    mc.require(bad is None, f"Disallowed meta/escape token in {src_path.name}: {bad.group(0) if bad else ''}")

    if mod in L1_MODULES:
        allowed = L1_ALLOWED_IMPORTS
    elif mod in L2_MODULES:
        allowed = L2_ALLOWED_IMPORTS
    elif mod == ROOT_MODULE:
        allowed = ROOT_ALLOWED_IMPORTS
    else:
        raise ValueError(f"Unknown module {mod}")

    seen_imports: list[str] = []
    non_import_lines: list[str] = []
    for lineno, line in enumerate(code.splitlines(), 1):
        stripped = line.strip()
        if not stripped:
            continue
        if stripped.startswith("import ") or " import " in f" {stripped}":
            m = IMPORT_RE.match(line)
            mc.require(m is not None, f"Malformed import at {src_path.name}:{lineno}: {line}")
            imp = m.group(1)
            mc.require(
                imp in allowed,
                f"Disallowed import in {mod} at {src_path.name}:{lineno}: {imp}",
            )
            seen_imports.append(imp)
        else:
            non_import_lines.append(stripped)

    if mod == ROOT_MODULE:
        mc.require(
            non_import_lines == [],
            f"Root module {mod} must be import-only; found code lines: {non_import_lines[:3]}",
        )
        mc.require(
            set(seen_imports) == set(ROOT_ALLOWED_IMPORTS),
            f"Root module {mod} must import all {len(ROOT_ALLOWED_IMPORTS)} submodules; got {seen_imports}",
        )
        return []

    audit_firewall_signatures(mod, code)
    public_decls, private_decls = mc.strict_scan_split(text, target=mod)
    mc.require(
        private_decls == [],
        f"Disallowed private declarations in {mod}: {[d['name'] for d in private_decls]}",
    )
    for decl in public_decls:
        cname = decl["name"]
        bad_words = sorted(set(mc.core.name_words(cname)) & mc.core.MARKET_WORDS)
        mc.require(
            cname in mc.core.MARKET_ALLOWED or not bad_words,
            f"Disallowed market word in {mod} declaration {cname}: {bad_words}",
        )
    return public_decls


def _lake_lean_env(work: Path) -> dict[str, str]:
    """Obtain LEAN_PATH from `lake env` in LEAN_ROOT and prepend `work` (Slot 11 only)."""
    lake_bin = str(mc.DEFAULT_LEAN.parent / "lake") if mc.DEFAULT_LEAN.is_file() else shutil.which("lake")
    mc.require(bool(lake_bin), "lake binary not found")
    proc = subprocess.run(
        [str(lake_bin), "env", "printenv", "LEAN_PATH"],
        cwd=LEAN_ROOT,
        text=True,
        capture_output=True,
        check=False,
    )
    mc.require(proc.returncode == 0, f"lake env printenv LEAN_PATH failed: {proc.stderr}")
    base_path = proc.stdout.strip()
    env = dict(os.environ)
    env["LEAN_PATH"] = f"{work}:{base_path}" if base_path else str(work)
    env["LEAN_NUM_THREADS"] = os.environ.get("LEAN_NUM_THREADS", "1")
    return env


def _compile_and_audit(
    registries: dict[str, list[dict[str, str]]],
    *,
    with_tampers: bool = False,
) -> tuple[dict[str, dict], list[dict], int]:
    lean_bin = os.environ.get("LEAN") or (str(mc.DEFAULT_LEAN) if mc.DEFAULT_LEAN.is_file() else shutil.which("lean"))
    mc.require(bool(lean_bin), "Lean binary not found")

    per_module: dict[str, dict] = {}
    modules_list: list[dict] = []

    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        env = _lake_lean_env(work)

        for mod in PACKAGE_MODULES:
            src_path = SOURCE_MAP[mod]
            rel_lean = Path(*mod.split(".")).with_suffix(".lean")
            (work / rel_lean).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src_path, work / rel_lean)
            proc = subprocess.run(
                [str(lean_bin), "-o", str(rel_lean.with_suffix(".olean")), str(rel_lean)],
                cwd=work,
                env=env,
                text=True,
                capture_output=True,
                check=False,
            )
            mc.require(proc.returncode == 0, f"Lean compile failed for {mod}: {proc.stdout}\n{proc.stderr}")
            mc.require(
                proc.stdout.strip() == "" and proc.stderr.strip() == "",
                f"Lean produced warnings/output compiling {mod}:\nSTDOUT: {proc.stdout}\nSTDERR: {proc.stderr}",
            )

        all_audited_decls: set[str] = set()
        for mod in PACKAGE_MODULES:
            allowed_axioms = mc.STANDARD_AXIOMS if mod in L2_MODULES else mc.ZERO_AXIOMS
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

            if mod == ROOT_MODULE:
                mc.require("ENV_AUDIT_DONE COUNT=0" in proc.stdout, f"Root module {mod} must have 0 constants")
                per_module[mod] = {
                    "module_constants": 0,
                    "axioms": [],
                    "constant_axioms": {},
                }
                modules_list.append({
                    "module": mod,
                    "layer": "root",
                    "kernel_checked": True,
                    "declarations": 0,
                    "theorems": 0,
                    "axiom_dependencies": {},
                })
                continue

            summary = mc.audit_environment(
                proc.stdout,
                registries[mod],
                target=mod,
                allowed_axioms=allowed_axioms,
            )
            constant_axioms: dict[str, list[str]] = {}
            for m in ENV_CONST_RE.finditer(proc.stdout):
                cname = m.group(1).strip()
                axs = sorted(a.strip() for a in m.group(2).split(",") if a.strip())
                disallowed = [a for a in axs if a not in allowed_axioms]
                mc.require(disallowed == [], f"Disallowed axioms on {mod} constant {cname}: {disallowed}")
                constant_axioms[cname] = axs
            mc.require(
                len(constant_axioms) == summary["module_constants"] and summary["module_constants"] > 0,
                f"Constant count mismatch in {mod}: {len(constant_axioms)} vs {summary['module_constants']}",
            )
            summary["constant_axioms"] = constant_axioms
            per_module[mod] = summary

            authored_names = [d["name"] for d in registries[mod]]
            authored_axioms = {
                name: constant_axioms[name]
                for name in authored_names
                if name in constant_axioms
            }
            mc.require(
                len(authored_axioms) == len(authored_names),
                f"Missing authored declarations in kernel env for {mod}",
            )
            all_audited_decls.update(authored_axioms.keys())
            modules_list.append({
                "module": mod,
                "layer": "L2-Mathlib" if mod in L2_MODULES else "L1-Init-0-axiom",
                "kernel_checked": True,
                "declarations": len(registries[mod]),
                "theorems": sum(1 for d in registries[mod] if d["kind"] == "theorem"),
                "axiom_dependencies": authored_axioms,
            })

        for req in REQUIRED_DECLARATIONS:
            mc.require(req in all_audited_decls, f"Missing required declaration: {req}")

        tamper_count = 0
        if with_tampers:
            tamper_env = {
                **os.environ,
                "BECOMING_OLEAN_ROOT": str(work),
                "BECOMING_SKIP_RECEIPT_TEST": "1",
            }
            tp = subprocess.run(
                [sys.executable, "-B", "-O", str(HERE / "test_continuous_concept_emergence_tampers.py")],
                cwd=str(HERE),
                env=tamper_env,
                capture_output=True,
                text=True,
                check=False,
            )
            mc.require(
                tp.returncode == 0,
                f"test_continuous_concept_emergence_tampers.py failed:\n{tp.stdout}\n{tp.stderr}",
            )
            tamper_count = 9

    return per_module, modules_list, tamper_count


def verify_existing_receipt(receipt_path: Path, registries: dict[str, list[dict[str, str]]]) -> dict:
    """Validate an existing receipt against live sources and strict L1/L2 axiom rules without recompiling."""
    mc.require(receipt_path.is_file(), f"Missing receipt for --check-only: {receipt_path}")
    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    for key in ("status", "toolchain", "utc", "source_paths", "source_sha256", "modules", "per_module_environment_audit"):
        mc.require(key in receipt, f"Missing required receipt key: {key}")
    mc.require(receipt["status"] == "passed", f"Receipt status is not passed: {receipt['status']}")
    mc.require(receipt["toolchain"] == mc.TOOLCHAIN, f"Toolchain mismatch: {receipt['toolchain']}")
    mc.require(receipt.get("l1_axioms") == [], f"Non-empty L1 axioms in receipt: {receipt.get('l1_axioms')}")
    mc.require(
        all(a in mc.STANDARD_AXIOMS for a in receipt.get("l2_axioms", [])),
        f"Disallowed L2 axioms in receipt: {receipt.get('l2_axioms')}",
    )
    for mod in PACKAGE_MODULES:
        src = SOURCE_MAP[mod]
        expected_rel = str(src.relative_to(LEAN_ROOT))
        mc.require(receipt["source_paths"].get(mod) == expected_rel, f"source_paths mismatch for {mod}")
        mc.require(receipt["source_sha256"].get(mod) == sha256_file(src), f"source_sha256 mismatch for {mod}")
        audit = receipt["per_module_environment_audit"].get(mod)
        mc.require(audit is not None, f"Missing per_module_environment_audit for {mod}")
        if mod == ROOT_MODULE:
            mc.require(audit["module_constants"] == 0, f"Root module {mod} must have 0 constants")
        else:
            allowed = mc.STANDARD_AXIOMS if mod in L2_MODULES else mc.ZERO_AXIOMS
            mc.require(audit["module_constants"] > 0, f"Empty environment audit for {mod}")
            mc.require(
                len(audit["constant_axioms"]) == audit["module_constants"],
                f"Constant count mismatch in receipt for {mod}",
            )
            for cname, axs in audit["constant_axioms"].items():
                mc.require(all(a in allowed for a in axs), f"Disallowed axioms on {cname}: {axs}")
            for decl in registries[mod]:
                mc.require(decl["name"] in audit["constant_axioms"], f"Missing declaration {decl['name']} in receipt")
    all_decls = {
        decl
        for entry in receipt["modules"]
        for decl in entry["axiom_dependencies"].keys()
    }
    for req in REQUIRED_DECLARATIONS:
        mc.require(req in all_decls, f"Missing required declaration in receipt: {req}")
    return receipt


def main() -> None:
    parser = argparse.ArgumentParser(description="Verify ContinuousConceptEmergence (Row CCE1).")
    parser.add_argument(
        "--check-only",
        action="store_true",
        help="Validate source hygiene, hashes, and axiom invariants against the existing receipt without recompiling.",
    )
    parser.add_argument(
        "--scan-only",
        action="store_true",
        help="Validate source hygiene, import allowlists, Firewall signatures, required declarations, and path safety without recompiling (EXACT_LEAN=0).",
    )
    parser.add_argument(
        "--with-tampers",
        action="store_true",
        help="Run negative tamper suite including live Lean semantic rejection against compiled workspace.",
    )
    args = parser.parse_args()

    audit_no_bare_asserts(Path(__file__).resolve())
    for py_name in ("check_continuous_concept_emergence.py", "test_continuous_concept_emergence_tampers.py"):
        py_path = HERE / py_name
        if py_path.is_file():
            mc.require(PATH_LEAK not in py_path.read_text(encoding="utf-8"), f"Absolute user path literal in {py_name}")

    registries: dict[str, list[dict[str, str]]] = {}
    for mod in PACKAGE_MODULES:
        src = SOURCE_MAP[mod]
        mc.require(src.is_file(), f"Missing source file for {mod}: {src}")
        registries[mod] = audit_source_hygiene(mod, src)

    if args.scan_only:
        all_scanned_decls = {
            d["name"]
            for mod in PACKAGE_MODULES
            for d in registries[mod]
        }
        for req in REQUIRED_DECLARATIONS:
            mc.require(req in all_scanned_decls, f"Missing required declaration in source scan: {req}")
        total_decls = sum(len(registries[m]) for m in PACKAGE_MODULES)
        total_thms = sum(sum(1 for d in registries[m] if d["kind"] == "theorem") for m in PACKAGE_MODULES)
        print(json.dumps({
            "mode": "scan-only",
            "status": "scan_passed",
            "target": TARGET,
            "row": "CCE1",
            "modules": len(PACKAGE_MODULES),
            "l1_modules": len(L1_MODULES),
            "l2_modules": len(L2_MODULES),
            "declarations": total_decls,
            "theorems": total_thms,
            "required_declarations": len(REQUIRED_DECLARATIONS),
            "python_optimize": not __debug__,
        }))
        return

    receipt_path = HERE / "continuous-concept-emergence-verification.json"
    if args.check_only:
        receipt = verify_existing_receipt(receipt_path, registries)
        print(json.dumps({
            "mode": "check-only",
            "status": receipt["status"],
            "modules": receipt["totals"]["modules"],
            "declarations": receipt["totals"]["declarations"],
            "theorems": receipt["totals"]["theorems"],
            "kernel_constants": receipt["totals"]["kernel_constants"],
            "l1_axioms": receipt["l1_axioms"],
            "l2_axioms": receipt["l2_axioms"],
            "utc": receipt["utc"],
            "python_optimize": not __debug__,
        }))
        return

    per_module, modules_list, tamper_count = _compile_and_audit(registries, with_tampers=args.with_tampers)

    source_paths = {
        mod: str(SOURCE_MAP[mod].relative_to(LEAN_ROOT))
        for mod in PACKAGE_MODULES
    }
    source_sha256 = {
        mod: sha256_file(SOURCE_MAP[mod])
        for mod in PACKAGE_MODULES
    }

    l1_axioms = sorted({a for m in L1_MODULES for a in per_module[m]["axioms"]})
    l2_axioms = sorted({a for m in L2_MODULES for a in per_module[m]["axioms"]})
    mc.require(l1_axioms == [], f"L1 modules must be strictly 0-axiom: {l1_axioms}")
    mc.require(
        all(a in mc.STANDARD_AXIOMS for a in l2_axioms),
        f"L2 modules must use only Std 3 axioms: {l2_axioms}",
    )

    total_decls = sum(m["declarations"] for m in modules_list)
    total_thms = sum(m["theorems"] for m in modules_list)
    total_consts = sum(e["module_constants"] for e in per_module.values())

    receipt = {
        "status": "passed",
        "target": TARGET,
        "row": "CCE1",
        "toolchain": mc.TOOLCHAIN,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "python_optimize": not __debug__,
        "tampers_checked": args.with_tampers,
        "tamper_count": tamper_count,
        "scope": (
            "Row CCE1 (Wave B1, ContinuousConceptEmergence): L1 0-axiom Init-only "
            "StageBoundaryCore (abstract HistorySplitBridge & ContinuousSignalMonitor interfaces, "
            "order-widening separation, Firewall 1 NEVER_CERTIFIED_BY_FINITE_LOGS, Firewall 2 "
            "Becoming.EvaluativeIndependence); L2 Mathlib Std-3 NonlinearSpectralBridge "
            "(Stage-0 1st-order blindness, 2nd-order Stein rank-2 orthogonal-invariant eigengap, "
            "W_DEGREE3_HIGHER_ORDER wall, R_BENIGN_NUISANCE cone separation, and W_SUBTHRESHOLD_SNR "
            "DEFEATED Ville birth vs. survival wall); L2 Mathlib Std-3 PassThroughBoundary "
            "(weight-decay shrinkage, operational pass-through dichotomy, anchor-lock exact retention, "
            "W_SUBCADENCE_SHIFT wall, and H2 DEFEATED transient-vs-terminal Pareto separation)."
        ),
        "source_paths": source_paths,
        "source_sha256": source_sha256,
        "l1_zero_axiom_modules": list(L1_MODULES),
        "l2_mathlib_modules": list(L2_MODULES),
        "l1_axioms": l1_axioms,
        "l2_axioms": l2_axioms,
        "totals": {
            "modules": len(PACKAGE_MODULES),
            "declarations": total_decls,
            "theorems": total_thms,
            "kernel_constants": total_consts,
        },
        "required_declarations": list(REQUIRED_DECLARATIONS),
        "modules": modules_list,
        "per_module_environment_audit": per_module,
    }

    receipt_path.write_text(json.dumps(receipt, indent=2, sort_keys=False) + "\n", encoding="utf-8")
    print(json.dumps({
        "status": receipt["status"],
        "modules": len(PACKAGE_MODULES),
        "declarations": total_decls,
        "theorems": total_thms,
        "kernel_constants": total_consts,
        "l1_axioms": l1_axioms,
        "l2_axioms": l2_axioms,
        "python_optimize": receipt["python_optimize"],
    }))


if __name__ == "__main__":
    main()
