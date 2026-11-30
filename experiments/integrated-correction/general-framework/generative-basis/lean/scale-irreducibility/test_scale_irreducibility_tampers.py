#!/usr/bin/env python3
"""AI-written (27 November 2026) unified axiom, hygiene, and 14-tamper audit suite for ScaleIrreducibility.

Pure stdlib + repo helpers, safe under `python3 -B -O` (uses explicit RuntimeError checks, never assert).
Runs all builds and negative tamper compilations in temporary directories without modifying `PACKAGE_DIR/.build`.
"""
from __future__ import annotations

import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

PACKAGE_DIR = Path(__file__).resolve().parent
LEAN_WS = PACKAGE_DIR.parent
BECOMING_DIR = LEAN_WS / "becoming"
if str(PACKAGE_DIR) not in sys.path:
    sys.path.insert(0, str(PACKAGE_DIR))
if str(LEAN_WS) not in sys.path:
    sys.path.insert(0, str(LEAN_WS))
if str(BECOMING_DIR) not in sys.path:
    sys.path.insert(0, str(BECOMING_DIR))

import check_becoming as core  # noqa: E402
import module_checker as mc  # noqa: E402
import check_scale_irreducibility as checker  # noqa: E402

PKG_SRC_DIR = PACKAGE_DIR / "ScaleIrreducibility"
MODULES = (
    ("ScaleIrreducibility.Core", PKG_SRC_DIR / "Core.lean"),
    ("ScaleIrreducibility.ContinuousMargin", PKG_SRC_DIR / "ContinuousMargin.lean"),
    ("ScaleIrreducibility.OperatorBoundary", PKG_SRC_DIR / "OperatorBoundary.lean"),
    ("ScaleIrreducibility.FourQuadrants", PKG_SRC_DIR / "FourQuadrants.lean"),
    ("ScaleIrreducibility.LearnedInterface", PKG_SRC_DIR / "LearnedInterface.lean"),
    ("ScaleIrreducibility", PACKAGE_DIR / "ScaleIrreducibility.lean"),
)
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(cond: bool, msg: object = "") -> None:
    if not cond:
        raise RuntimeError(str(msg) if msg else "ScaleIrreducibility tamper/hygiene check failed")


def scan_source_hygiene(label: str, src: str) -> None:
    stripped = mc.strict_code_only(src)
    for kw in ("sorry", "admit", "native_decide", "private", "lemma", "class", "axiom", "opaque", "unsafe", "implemented_by"):
        require(not re.search(rf"\b{kw}\b", stripped), f"[{label}] Forbidden Lean keyword `{kw}` found")
    require(not re.search(r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:scoped|local)?\s*instance\b(?:\s*[:(\[{])", stripped), f"[{label}] Unnamed `instance` found")
    if label == "ScaleIrreducibility":
        return
    reg = mc.strict_scan(src, label)
    bad_decls = [
        item["name"]
        for item in reg
        if any(word in core.MARKET_WORDS for word in core.name_words(item["name"]))
    ]
    require(not bad_decls, f"[{label}] Forbidden market words in declaration names: {bad_decls}")


def audit_module_axioms_exact(
    mod_name: str,
    src: str,
    build_dir: Path,
    lean_command: list[str],
    lean_env: dict[str, str],
) -> dict:
    if mod_name == "ScaleIrreducibility":
        return {"theorems": 0, "declarations": 0, "with_axioms": {}}
    reg = mc.strict_scan(src, mod_name)
    full_names: list[tuple[str, str]] = [(item["kind"], item["name"]) for item in reg]
    items_lit = ", ".join(f'("{kind}", `{fqn})' for kind, fqn in full_names)
    audit_lines = [
        "import Lean",
        f"import {mod_name}",
        "open Lean Elab Command",
        f"def auditItems : Array (String × Name) := #[{items_lit}]",
        "#eval show CommandElabM Unit from do",
        "  for (kind, fqn) in auditItems do",
        "    let axs ← liftCoreM <| Lean.collectAxioms fqn",
        '    IO.println s!"AXIOM_ROW\\t{kind}\\t{fqn}\\t{axs.toList}"',
    ]

    with tempfile.TemporaryDirectory() as td:
        audit_file = Path(td) / (mod_name.replace(".", "_") + "_AxiomAudit.lean")
        audit_file.write_text("\n".join(audit_lines) + "\n", encoding="utf-8")
        res = subprocess.run(
            [*lean_command, str(audit_file)],
            env=lean_env,
            cwd=str(LEAN_WS),
            capture_output=True,
            text=True,
        )
    require(res.returncode == 0, f"Axiom audit failed for {mod_name}:\n{res.stderr}\n{res.stdout}")

    found_rows: dict[str, tuple[str, list[str]]] = {}
    for line in res.stdout.splitlines():
        if not line.startswith("AXIOM_ROW\t"):
            continue
        _, kind, fqn, raw_axs = line.split("\t", 3)
        axs = [a.strip() for a in raw_axs.strip("[] ").split(",") if a.strip()]
        found_rows[fqn] = (kind, axs)

    require(
        len(found_rows) == len(full_names),
        f"[{mod_name}] AXIOM_ROW count mismatch: expected {len(full_names)}, got {len(found_rows)}",
    )
    thms = 0
    with_axioms: dict[str, list[str]] = {}
    for _, fqn in full_names:
        kind, axs = found_rows[fqn]
        if kind == "theorem":
            thms += 1
        if axs:
            with_axioms[fqn] = axs
        if mod_name in ("ScaleIrreducibility.Core", "ScaleIrreducibility.LearnedInterface"):
            require(not axs, f"[{mod_name}] Core theorem/def {fqn} must have 0 axioms; got {axs}")
        else:
            require(set(axs).issubset(STANDARD_AXIOMS), f"[{mod_name}] Non-standard axioms in {fqn}: {axs}")

    return {"theorems": thms, "declarations": len(full_names), "with_axioms": with_axioms}


def run_negative_tamper(
    name: str,
    src_path: Path,
    target: str,
    replacement: str,
    lean_command: list[str],
    lean_env: dict[str, str],
) -> None:
    src = src_path.read_text(encoding="utf-8")
    require(target in src, f"Tamper target missing for {name} in {src_path.name}: {target!r}")
    mutated = src.replace(target, replacement, 1)
    with tempfile.TemporaryDirectory() as td:
        mut_file = Path(td) / src_path.name
        mut_file.write_text(mutated, encoding="utf-8")
        res = subprocess.run(
            [*lean_command, str(mut_file)],
            env=lean_env,
            cwd=str(LEAN_WS),
            capture_output=True,
            text=True,
        )
    combined = res.stdout + "\n" + res.stderr
    require(res.returncode != 0, f"Tamper {name} unexpectedly compiled cleanly!")
    require(
        re.search(rf"{re.escape(mut_file.name)}:\d+:\d+:\s*error:", combined) is not None,
        f"Tamper {name} failed without a Lean diagnostic inside {mut_file.name}:\n{combined}",
    )
    for infra_err in (
        "unknown module prefix",
        "bad import",
        "no such file or directory",
        "file not found",
        "cannot evaluate",
        "environment already contains",
        "Traceback",
    ):
        require(infra_err.lower() not in combined.lower(), f"Tamper {name} failed due to infra error ({infra_err}):\n{combined}")
    print(f"[PASS] {name} rejected by Lean type/proof error (exit={res.returncode})")


def tamper_specs() -> list[tuple[str, Path, str, str]]:
    path_l1 = MODULES[0][1]
    path_l2 = MODULES[1][1]
    path_l3 = MODULES[2][1]
    path_pt = MODULES[3][1]
    return [
        (
            "T1_drop_adversary_lift",
            path_l1,
            "(lift : ∀ w a x', PA.step (proj w) a x' → ∃ b w', PW.step w b w' ∧ proj w' = x')",
            "(lift : True)",
        ),
        (
            "T2_drop_total_preorder",
            path_l1,
            "(total : ∀ s t, le s t ∨ le t s)",
            "(total : True)",
        ),
        (
            "T3_relax_exposure_conservation",
            path_l1,
            "(hCons : ∀ e ss, 1 ≤ ss.length → stress e c ≤ sumList (route e ss) (fun e' => stress e' c))",
            "(hCons : ∀ e ss, 1 ≤ ss.length → stress e c ≤ sumList (route e ss) (fun e' => stress e' c) + 1)",
        ),
        (
            "T4_drop_cross_supply_bound",
            path_l1,
            "CrossSupplyLive (i, q) u ↔ q ≤ getNat u i",
            "CrossSupplyLive (i, q) u ↔ True",
        ),
        (
            "T5_inflate_exponential_bound",
            path_l1,
            "(m + 1) ^ d ≤ codes.length)",
            "(m + 1) ^ d + 1 ≤ codes.length)",
        ),
        (
            "T6_collapse_hierarchy_budget",
            path_l1,
            "RateContextWithin (k + 1) ((separator k, k + 1), 1) ∧",
            "RateContextWithin k ((separator k, k + 1), 1) ∧",
        ),
        (
            "T7_flip_dissipation_ceiling",
            path_l1,
            "k * μ ≤ S_ext :=",
            "k * μ + 1 ≤ S_ext :=",
        ),
        (
            "T8_drop_optimum_room",
            path_l1,
            "(hRoom : Optimum.Room [false] [true] eligible)",
            "(hRoom : True)",
        ),
        (
            "T9_relax_epsilon_half_bound",
            path_l2,
            "{ε : ℝ} (hεHalf : ε < 1 / 2)",
            "{ε : ℝ} (hεHalf : ε ≤ 1 / 2)",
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
            "theorem l3_local_and_basis_summary_fails {ε : ℝ} (hε1 : ε < 1) :",
            "theorem l3_local_and_basis_summary_fails {ε : ℝ} (hε1 : ε ≤ 1) :",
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


def run_rule9_periodic_table_join_check(lean_command: list[str], lean_env: dict[str, str]) -> None:
    snippet_src = """import Lean
import ScaleIrreducibility.FourQuadrants

open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let pt := `Becoming.ScaleIrreducibility.FourQuadrants.scaleIrreducibility_four_quadrants_hold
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
"""
    with tempfile.TemporaryDirectory() as td:
        snippet = Path(td) / "PeriodicTableRule9Check.lean"
        snippet.write_text(snippet_src, encoding="utf-8")
        res = subprocess.run(
            [*lean_command, str(snippet)],
            env=lean_env,
            cwd=str(LEAN_WS),
            capture_output=True,
            text=True,
        )
    require(
        res.returncode == 0 and "PERIODIC_TABLE_RULE9_OK" in res.stdout,
        f"cross-layer conjunction Rule 9 join check failed:\n{res.stdout}\n{res.stderr}",
    )
    print("[PASS] Unified cross-layer conjunction Rule 9 downward dependencies verified.")


def run_all_tampers(build_dir: Path, lean_command: list[str], ml_libs: list[Path]) -> None:
    lean_env = {**os.environ, "LEAN_PATH": ":".join([str(build_dir)] + [str(p) for p in ml_libs])}
    for mod_name, path in MODULES:
        src = path.read_text(encoding="utf-8")
        scan_source_hygiene(mod_name, src)
        audit_module_axioms_exact(mod_name, src, build_dir, lean_command, lean_env)
    run_rule9_periodic_table_join_check(lean_command, lean_env)
    specs = tamper_specs()
    require(len(specs) == 14, f"Expected 14 tamper specs, found {len(specs)}")
    for name, src_path, target, replacement in specs:
        run_negative_tamper(name, src_path, target, replacement, lean_command, lean_env)
    print("[PASS] All 14 negative semantic tampers rejected cleanly.")


def main() -> int:
    command, _, _ = checker.resolve_lean_binary()
    packages_dir, ml_libs = checker.mathlib_paths()
    index = checker.build_module_index()
    order, mathlib_imports = checker.resolve_closure(index, checker.TARGET_MODULE)
    checker.check_mathlib_whitelist(packages_dir, mathlib_imports)
    paths = {name: index[name][0] for name in order}
    sources = {name: paths[name].read_bytes() for name in order}

    local_lib = LEAN_WS / ".lake/build/lib/lean"
    prebuilt_lib = local_lib if local_lib.is_dir() else (checker.resolve_mathlib_project() / ".lake/build/lib/lean")
    if prebuilt_lib.is_dir():
        compile_targets = [name for name in order if name.startswith("ScaleIrreducibility")]
        extra_libs = [prebuilt_lib, *ml_libs]
    else:
        compile_targets = order
        extra_libs = list(ml_libs)

    with tempfile.TemporaryDirectory() as td:
        build_dir = Path(td)
        lean_env = {**os.environ, "LEAN_PATH": ":".join([str(build_dir)] + [str(p) for p in extra_libs])}
        target_set = set(compile_targets)
        needs_map = {
            name: sorted(dep for dep in core.imports_of(sources[name]) if dep in target_set)
            for name in compile_targets
        }

        def compile_mod(mod_name: str) -> None:
            out_olean = build_dir / (mod_name.replace(".", "/") + ".olean")
            out_olean.parent.mkdir(parents=True, exist_ok=True)
            is_pkg = mod_name.startswith("ScaleIrreducibility")
            mod_root = paths[mod_name].parents[len(mod_name.split(".")) - 1]
            run_cwd = PACKAGE_DIR if is_pkg else mod_root
            src_arg = (mod_name.replace(".", "/") + ".lean") if is_pkg else str(paths[mod_name].relative_to(mod_root))
            res = subprocess.run(
                [*command, "-o", str(out_olean), src_arg],
                env=lean_env,
                cwd=str(run_cwd),
                capture_output=True,
                text=True,
            )
            combined = (res.stdout + "\n" + res.stderr).strip()
            if mod_name.startswith("ScaleIrreducibility"):
                require(
                    res.returncode == 0 and not combined,
                    f"Clean build for {mod_name} failed or emitted output (exit={res.returncode}):\n{combined}",
                )
            else:
                require(
                    res.returncode == 0 and "error:" not in combined and "warning:" not in combined,
                    f"Upstream build for {mod_name} failed (exit={res.returncode}):\n{combined}",
                )

        tasks = {name: (needs_map[name], (lambda n=name: compile_mod(n))) for name in compile_targets}
        core.run_graph(tasks)
        run_all_tampers(build_dir, command, extra_libs)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
