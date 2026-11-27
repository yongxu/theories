#!/usr/bin/env python3
"""Unified axiom, hygiene, and 14-tamper audit suite for ScaleIrreducibility (L1 + L2 + L3 + PeriodicTable).

Pure stdlib, safe under `python3 -B -O` (uses explicit RuntimeError checks, never assert).
"""
from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[6]
LEAN_WS = ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean"
SCRATCH_BUILD = LEAN_WS / "becoming/scratch_build.py"
PACKAGE_DIR = Path(__file__).resolve().parent
PKG_SRC_DIR = PACKAGE_DIR / "ScaleIrreducibility"

MODULES = (
    ("ScaleIrreducibility.Core", PKG_SRC_DIR / "Core.lean"),
    ("ScaleIrreducibility.ContinuousMargin", PKG_SRC_DIR / "ContinuousMargin.lean"),
    ("ScaleIrreducibility.OperatorBoundary", PKG_SRC_DIR / "OperatorBoundary.lean"),
    ("ScaleIrreducibility.PeriodicTable", PKG_SRC_DIR / "PeriodicTable.lean"),
)

FORBIDDEN_MARKET_WORDS = ("cost", "price", "pay", "spend", "profit", "fee", "budget")
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run_scratch_build(tree: Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, "-B", str(SCRATCH_BUILD), str(tree), "ScaleIrreducibility.Core"],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
    )


def parse_build_json(stdout: str) -> dict:
    idx = stdout.rfind("\n{")
    raw = stdout[idx + 1 :] if idx >= 0 else stdout
    return json.loads(raw)


def get_base_lean_path() -> str:
    res = subprocess.run(
        ["lake", "env", "printenv", "LEAN_PATH"],
        cwd=str(LEAN_WS),
        capture_output=True,
        text=True,
    )
    if res.returncode != 0:
        raise RuntimeError(f"lake env printenv LEAN_PATH failed:\n{res.stderr}\n{res.stdout}")
    return res.stdout.strip()


_LEAN_BIN_CACHE: str | None = None


def get_lean_bin() -> str:
    global _LEAN_BIN_CACHE
    if _LEAN_BIN_CACHE is None:
        res = subprocess.run(
            ["lake", "env", "which", "lean"],
            cwd=str(LEAN_WS),
            capture_output=True,
            text=True,
        )
        if res.returncode != 0:
            raise RuntimeError(f"lake env which lean failed:\n{res.stderr}\n{res.stdout}")
        _LEAN_BIN_CACHE = res.stdout.strip()
    return _LEAN_BIN_CACHE


def run_lake_lean(args: list[str], extra_lean_path: Path, base_lp: str) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["LEAN_PATH"] = f"{extra_lean_path}:{base_lp}"
    return subprocess.run(
        [get_lean_bin(), *args],
        cwd=str(LEAN_WS),
        env=env,
        capture_output=True,
        text=True,
    )


def scan_source_hygiene(label: str, src: str) -> None:
    decl_names = re.findall(
        r"^(?:(?:noncomputable|protected)\s+)?(?:theorem|def|structure|inductive|abbrev)\s+([A-Za-z0-9_'.«»]+)",
        src,
        flags=re.M,
    )
    bad_decls = [
        name
        for name in decl_names
        if any(word in name.lower() for word in FORBIDDEN_MARKET_WORDS)
    ]
    if bad_decls:
        raise RuntimeError(f"[{label}] Forbidden market words in declaration names: {bad_decls}")

    # Strip /-! ... -/ docstrings and -- comments before checking Lean keywords
    stripped = re.sub(r"/-[-!].*?-/", "", src, flags=re.S)
    stripped = re.sub(r"--[^\n]*", "", stripped)
    for kw in ("sorry", "admit", "native_decide", "private", "lemma", "class", "axiom"):
        if re.search(rf"\b{kw}\b", stripped):
            raise RuntimeError(f"[{label}] Forbidden Lean keyword `{kw}` found")
    if re.search(r"(?m)^\s*instance\s", stripped):
        raise RuntimeError(f"[{label}] Unnamed `instance` found")


def audit_module_axioms(mod_name: str, src: str, build_dir: Path, base_lp: str) -> dict:
    # Extract authored top-level declaration names from source
    decls = re.findall(
        r"^(?:(?:noncomputable|protected)\s+)?(theorem|def|structure|inductive|abbrev)\s+([A-Za-z0-9_'.«»]+)",
        src,
        flags=re.M,
    )
    ns_match = re.search(r"^namespace\s+([A-Za-z0-9_.]+)", src, flags=re.M)
    if not ns_match:
        raise RuntimeError(f"[{mod_name}] Missing namespace header")
    ns = ns_match.group(1)

    audit_lines = [
        "import Lean",
        f"import {mod_name}",
        "open Lean Elab Command",
        "#eval show CommandElabM Unit from do",
        "  let env ← getEnv",
    ]
    full_names = []
    for kind, short in decls:
        fqn = f"{ns}.{short}"
        full_names.append((kind, fqn))
        audit_lines.append(f"  let axs ← liftCoreM <| Lean.collectAxioms `{fqn}")
        audit_lines.append(f"  IO.println s!\"AXIOM_ROW\\t{kind}\\t{fqn}\\t{{axs.toList}}\"")

    audit_file = build_dir / (mod_name.replace(".", "_") + "_AxiomAudit.lean")
    audit_file.write_text("\n".join(audit_lines) + "\n", encoding="utf-8")
    res = run_lake_lean([str(audit_file)], build_dir, base_lp)
    if res.returncode != 0:
        raise RuntimeError(f"Axiom audit failed for {mod_name}:\n{res.stderr}\n{res.stdout}")

    thms = 0
    bad_axioms: dict[str, list[str]] = {}
    with_axioms: dict[str, list[str]] = {}
    for line in res.stdout.splitlines():
        if not line.startswith("AXIOM_ROW\t"):
            continue
        _, kind, fqn, raw_axs = line.split("\t", 3)
        if kind == "theorem":
            thms += 1
        axs = [a.strip() for a in raw_axs.strip("[] ").split(",") if a.strip()]
        if axs:
            with_axioms[fqn] = axs
        if not set(axs).issubset(STANDARD_AXIOMS):
            bad_axioms[fqn] = axs

    if bad_axioms:
        raise RuntimeError(f"[{mod_name}] Non-standard axioms detected: {bad_axioms}")
    return {
        "theorems": thms,
        "declarations": len(full_names),
        "with_axioms": with_axioms,
    }


def check_clean_builds_and_hygiene(build_dir: Path, base_lp: str) -> dict[str, dict]:
    # 1. Hygiene scan across all 4 modules
    sources: dict[str, str] = {}
    for mod_name, path in MODULES:
        src = path.read_text(encoding="utf-8")
        scan_source_hygiene(mod_name, src)
        sources[mod_name] = src

    # 2. Core 0-axiom build via scratch_build.py
    core_res = run_scratch_build(PACKAGE_DIR)
    if core_res.returncode != 0:
        raise RuntimeError(f"Core build failed:\n{core_res.stderr}\n{core_res.stdout}")
    core_report = parse_build_json(core_res.stdout)
    if core_report.get("failed"):
        raise RuntimeError(f"Core build failed: {core_report}")
    if core_report.get("unclean"):
        raise RuntimeError(f"Core build reported unclean steps: {core_report['unclean']}")
    core_audit = core_report["audits"]["ScaleIrreducibility.Core"]
    if core_audit.get("with_axioms"):
        raise RuntimeError(f"Core must have 0 axioms; found: {core_audit['with_axioms']}")

    # 3. Build all 4 modules cleanly into build_dir (.olean cache) with zero warnings
    (build_dir / "ScaleIrreducibility").mkdir(parents=True, exist_ok=True)
    for mod_name, path in MODULES:
        olean = build_dir / (mod_name.replace(".", "/") + ".olean")
        res = run_lake_lean(["-R", str(PACKAGE_DIR), "-o", str(olean), str(path)], build_dir, base_lp)
        combined = (res.stdout + "\n" + res.stderr).strip()
        if res.returncode != 0 or combined:
            raise RuntimeError(
                f"Clean build for {mod_name} failed or emitted output (exit={res.returncode}):\n{combined}"
            )

    audits: dict[str, dict] = {"ScaleIrreducibility.Core": core_audit}
    for mod_name, path in MODULES[1:]:
        audits[mod_name] = audit_module_axioms(mod_name, sources[mod_name], build_dir, base_lp)
    return audits


def run_core_tamper_tests() -> None:
    src = MODULES[0][1].read_text(encoding="utf-8")
    core_tampers = [
        (
            "T1_drop_adversary_lift",
            "(lift : ∀ w a x', PA.step (proj w) a x' → ∃ b w', PW.step w b w' ∧ proj w' = x')",
            "(lift : True)",
        ),
        (
            "T2_drop_total_preorder",
            "(total : ∀ s t, le s t ∨ le t s)",
            "(total : True)",
        ),
        (
            "T3_relax_exposure_conservation",
            "(hCons : ∀ e ss, stress e c ≤ sumList (route e ss) (fun e' => stress e' c))",
            "(hCons : ∀ e ss, stress e c ≤ sumList (route e ss) (fun e' => stress e' c) + 1)",
        ),
        (
            "T4_drop_cross_supply_bound",
            "CrossSupplyLive (i, q) u ↔ q ≤ getNat u i",
            "CrossSupplyLive (i, q) u ↔ True",
        ),
        (
            "T5_inflate_exponential_bound",
            "(m + 1) ^ d ≤ codes.length)",
            "(m + 1) ^ d + 1 ≤ codes.length)",
        ),
        (
            "T6_collapse_hierarchy_budget",
            "AdmissibleWithin (k + 1) (separator k) ∧",
            "AdmissibleWithin k (separator k) ∧",
        ),
        (
            "T7_flip_dissipation_ceiling",
            "k * μ ≤ S_ext :=",
            "k * μ + 1 ≤ S_ext :=",
        ),
        (
            "T8_drop_optimum_room",
            "(hRoom : Optimum.Room [false] [true] eligible)",
            "(hRoom : True)",
        ),
    ]
    for name, target, replacement in core_tampers:
        if target not in src:
            raise RuntimeError(f"Tamper target missing for {name}")
        mutated = src.replace(target, replacement, 1)
        with tempfile.TemporaryDirectory() as td:
            pkg = Path(td)
            sub = pkg / "ScaleIrreducibility"
            sub.mkdir(parents=True)
            (sub / "Core.lean").write_text(mutated, encoding="utf-8")
            res = run_scratch_build(pkg)
            if res.returncode == 0:
                raise RuntimeError(f"Tamper {name} unexpectedly compiled cleanly!")
            print(f"[PASS] {name} rejected by Lean (exit={res.returncode})")


def run_l2_l3_tamper_tests(build_dir: Path, base_lp: str) -> None:
    path_l2 = MODULES[1][1]
    path_l3 = MODULES[2][1]
    path_pt = MODULES[3][1]

    tampers = [
        (
            "T9_relax_epsilon_half_bound",
            path_l2,
            "{ε : ℝ} (hε0 : 0 ≤ ε) (hεHalf : ε < 1 / 2)",
            "{ε : ℝ} (hε0 : 0 ≤ ε) (hεHalf : ε ≤ 1 / 2)",
        ),
        (
            "T10_inflate_convex_hedge_cap",
            path_l2,
            "(∀ μ : FinDist Bool,\n      min (expectedMargin twoContextMargin false μ)\n          (expectedMargin twoContextMargin true μ) ≤ 1 / 2)",
            "(∀ μ : FinDist Bool,\n      min (expectedMargin twoContextMargin false μ)\n          (expectedMargin twoContextMargin true μ) ≤ 1 / 3)",
        ),
        (
            "T11_break_dobrushin_alpha_lt_one",
            path_l2,
            "(hα0 : 0 ≤ α) (hα1 : α < 1) (hε0 : 0 ≤ ε)",
            "(hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hε0 : 0 ≤ ε)",
        ),
        (
            "T12_inflate_bell_local_summary_tolerance",
            path_l3,
            "theorem l3_local_and_basis_summary_fails {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :",
            "theorem l3_local_and_basis_summary_fails {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :",
        ),
        (
            "T13_flip_center_scale_jump_condition",
            path_l3,
            "theorem l3_subalgebra_center_scale_jump (k m : Nat) (hm : 1 ≤ m) :",
            "theorem l3_subalgebra_center_scale_jump (k m : Nat) (hm : 0 ≤ m) :",
        ),
        (
            "T14_strengthen_chsh_separable_to_bell",
            path_pt,
            "(2 : ℝ) < (bellPhiPlus.mat * bellChshOp).trace.re ∧",
            "(3 : ℝ) < (bellPhiPlus.mat * bellChshOp).trace.re ∧",
        ),
    ]

    for name, src_path, target, replacement in tampers:
        src = src_path.read_text(encoding="utf-8")
        if target not in src:
            raise RuntimeError(f"Tamper target missing for {name} in {src_path.name}")
        mutated = src.replace(target, replacement, 1)
        with tempfile.TemporaryDirectory() as td:
            mut_file = Path(td) / src_path.name
            mut_file.write_text(mutated, encoding="utf-8")
            res = run_lake_lean([str(mut_file)], build_dir, base_lp)
            if res.returncode == 0:
                raise RuntimeError(f"Tamper {name} unexpectedly compiled cleanly!")
            print(f"[PASS] {name} rejected by Lean (exit={res.returncode})")


def run_rule9_periodic_table_join_check(build_dir: Path, base_lp: str) -> None:
    snippet = build_dir / "PeriodicTableRule9Check.lean"
    snippet.write_text(
        """import Lean
import ScaleIrreducibility.PeriodicTable

open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let pt := `Becoming.ScaleIrreducibility.PeriodicTable.scale_irreducibility_periodic_table
  let op := `Becoming.ScaleIrreducibility.OperatorBoundary.l3_simultaneous_readout_break
  let checks : List (Name × Name) := [
    (op, `UniversalKernel.l3_pauli_not_joint_povm_compatible),
    (op, `UniversalKernel.l3_pauliZ_not_nondisturbing),
    (pt, `UniversalKernel.ContractiveTube.certifies_kernel),
    (pt, `UniversalKernel.l2_classical_universal_broadcastable),
    (pt, `UniversalKernel.l3_full_quantum_violates_bell_local),
    (pt, `UniversalKernel.l3_no_universal_quantum_cloning),
    (pt, `UniversalKernel.l3_separable_bell_local)
  ]
  for (caller, callee) in checks do
    let some info := env.find? caller
      | throwError "missing caller {caller}"
    let used := info.getUsedConstantsAsSet
    unless used.contains callee do
      throwError "Rule 9 violation: {caller} does not reference {callee}"
  IO.println "PERIODIC_TABLE_RULE9_OK"
""",
        encoding="utf-8",
    )
    res = run_lake_lean([str(snippet)], build_dir, base_lp)
    if res.returncode != 0 or "PERIODIC_TABLE_RULE9_OK" not in res.stdout:
        raise RuntimeError(
            f"Periodic Table Rule 9 join check failed:\n{res.stdout}\n{res.stderr}"
        )
    print("[PASS] Unified Periodic Table Rule 9 downward dependencies verified.")


def check_learned_interface(build_dir: Path, base_lp: str) -> dict:
    li_path = PKG_SRC_DIR / "LearnedInterface.lean"
    src = li_path.read_text(encoding="utf-8")
    scan_source_hygiene("ScaleIrreducibility.LearnedInterface", src)

    lake_olean_root = LEAN_WS / ".lake" / "build" / "lib" / "lean"
    li_dir = build_dir / "learned_interface_overlay"
    (li_dir / "ScaleIrreducibility").mkdir(parents=True, exist_ok=True)
    for olean in (build_dir / "ScaleIrreducibility").glob("*.olean"):
        target = li_dir / "ScaleIrreducibility" / olean.name
        if not target.exists():
            target.symlink_to(olean)

    # Always compile fresh GenerativeViability.Core and Becoming.SharedEncounter into li_dir
    # so stale cached .olean files cannot mask source changes.
    (li_dir / "GenerativeViability").mkdir(parents=True, exist_ok=True)
    res = run_lake_lean(
        [
            "-R",
            str(LEAN_WS / "generative-viability"),
            "-o",
            str(li_dir / "GenerativeViability" / "Core.olean"),
            str(LEAN_WS / "generative-viability" / "GenerativeViability" / "Core.lean"),
        ],
        li_dir,
        base_lp,
    )
    if res.returncode != 0:
        raise RuntimeError(f"GenerativeViability.Core build failed:\n{res.stdout}\n{res.stderr}")

    se_src = ROOT / "experiments" / "shared-encounter" / "lean" / "Becoming" / "SharedEncounter.lean"
    se_tmp = build_dir / "shared_encounter_only"
    (se_tmp / "Becoming").mkdir(parents=True, exist_ok=True)
    res = run_lake_lean(
        [
            "-R",
            str(se_src.parent.parent),
            "-o",
            str(se_tmp / "Becoming" / "SharedEncounter.olean"),
            str(se_src),
        ],
        li_dir,
        base_lp,
    )
    if res.returncode != 0:
        raise RuntimeError(f"Becoming.SharedEncounter build failed:\n{res.stdout}\n{res.stderr}")
    (li_dir / "Becoming").mkdir(parents=True, exist_ok=True)
    for olean in (lake_olean_root / "Becoming").glob("*.olean"):
        if olean.name == "SharedEncounter.olean":
            continue
        target = li_dir / "Becoming" / olean.name
        if not target.exists():
            target.symlink_to(olean)
    shutil.copy2(se_tmp / "Becoming" / "SharedEncounter.olean", li_dir / "Becoming" / "SharedEncounter.olean")

    li_olean = li_dir / "ScaleIrreducibility" / "LearnedInterface.olean"
    res = run_lake_lean(["-R", str(PACKAGE_DIR), "-o", str(li_olean), str(li_path)], li_dir, base_lp)
    combined = (res.stdout + "\n" + res.stderr).strip()
    if res.returncode != 0 or combined:
        raise RuntimeError(
            f"Clean build for ScaleIrreducibility.LearnedInterface failed or emitted output:\n{combined}"
        )

    audit = audit_module_axioms("ScaleIrreducibility.LearnedInterface", src, li_dir, base_lp)
    if audit["with_axioms"]:
        raise RuntimeError(f"ScaleIrreducibility.LearnedInterface must have 0 axioms; found: {audit['with_axioms']}")

    snippet = li_dir / "LearnedInterfaceRule9Check.lean"
    snippet.write_text(
        """import Lean
import ScaleIrreducibility.LearnedInterface

open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let checks : List (Name × Name) := [
    (`Becoming.ScaleIrreducibility.LearnedInterface.exact_learned_interface,
     `Becoming.ScaleIrreducibility.exactSummary_card_lower_bound),
    (`Becoming.ScaleIrreducibility.LearnedInterface.exact_after_probe,
     `Becoming.exactSummary_iff_fibers),
    (`Becoming.ScaleIrreducibility.LearnedInterface.cleanCalib_iff_zero_xorDebit,
     `GenerativeViability.xorDebit),
    (`Becoming.ScaleIrreducibility.LearnedInterface.mutual_encounter_zero_xorDebit_creates_both_capacities,
     `Becoming.SharedEncounter.mutual_encounter_creates_both_capacities),
    (`Becoming.ScaleIrreducibility.LearnedInterface.xor_probe_refinement_exact_interface,
     `Becoming.ScaleIrreducibility.LearnedInterface.exact_after_probe),
    (`Becoming.ScaleIrreducibility.LearnedInterface.xor_probe_refinement_exact_interface,
     `Becoming.ScaleIrreducibility.LearnedInterface.exact_learned_interface)
  ]
  for (caller, callee) in checks do
    let some info := env.find? caller
      | throwError "missing caller {caller}"
    let used := info.getUsedConstantsAsSet
    unless used.contains callee do
      throwError "Rule 9 violation: {caller} does not reference {callee}"
  IO.println "LEARNED_INTERFACE_RULE9_OK"
""",
        encoding="utf-8",
    )
    join_res = run_lake_lean([str(snippet)], li_dir, base_lp)
    if join_res.returncode != 0 or "LEARNED_INTERFACE_RULE9_OK" not in join_res.stdout:
        raise RuntimeError(
            f"LearnedInterface Rule 9 join check failed:\n{join_res.stdout}\n{join_res.stderr}"
        )
    print(
        f"[PASS] Clean 0-axiom LearnedInterface join: {audit['theorems']} theorems, "
        f"{audit['declarations']} declarations, with_axioms={audit['with_axioms']}"
    )
    return audit


def main() -> int:
    base_lp = get_base_lean_path()
    with tempfile.TemporaryDirectory() as build_tmp:
        build_dir = Path(build_tmp)
        try:
            audits = check_clean_builds_and_hygiene(build_dir, base_lp)
            core = audits["ScaleIrreducibility.Core"]
            print(
                f"[PASS] Clean 0-axiom L1 Core: {core['theorems']} theorems, "
                f"{core['declarations']} declarations, with_axioms={core['with_axioms']}"
            )
            for mod_name in (
                "ScaleIrreducibility.ContinuousMargin",
                "ScaleIrreducibility.OperatorBoundary",
                "ScaleIrreducibility.PeriodicTable",
            ):
                au = audits[mod_name]
                used = sorted({ax for axs in au["with_axioms"].values() for ax in axs})
                print(
                    f"[PASS] Clean L2/L3 module {mod_name}: {au['theorems']} theorems, "
                    f"{au['declarations']} declarations, axioms_used={used}"
                )
            check_learned_interface(build_dir, base_lp)
            run_rule9_periodic_table_join_check(build_dir, base_lp)
            run_core_tamper_tests()
            run_l2_l3_tamper_tests(build_dir, base_lp)
        finally:
            pkg_build = PACKAGE_DIR / ".build"
            if pkg_build.exists():
                shutil.rmtree(pkg_build)
    print("[PASS] All 14 negative tampers + LearnedInterface verified; all artifacts cleaned.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
