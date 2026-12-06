#!/usr/bin/env python3
"""Run static lexical/hygiene/receipt controls (Phase 1 `--static-only`) and full Lean audit,
HeadlineContracts drift, and semantic-wall tamper controls (Phase 2 Slot 8) on Tier1UnifiedSpine.

Strictly `-O`-safe (zero bare `assert` statements), single-threaded (`-j1`, `LEAN_NUM_THREADS=1`,
`BECOMING_LEAN_SLOTS=1`).
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import sys
import tempfile

sys.dont_write_bytecode = True
import check_tier1_unified_spine as check

PRELUDE = """import Tier1UnifiedSpine
open Tier1UnifiedSpine QuantumDeepFoundations CrossScaleUnification AlignmentFrontiers
open MeasureTheory InformationTheory Becoming.Kernel.Modal QuantumOperatorLayer
open scoped Matrix Kronecker BigOperators ENNReal
"""

WALLS: dict[str, tuple[str, str, str, str]] = {
    "pbr_single_copy_kl_top_bypass": (
        """epistemicMu0 ⟂ₘ epistemicMu1""",
        """exact pbr_continuous_vs_single_copy_epistemic_wall.1.1""",
        """have h := pbr_general_angle_measure_mutuallySingular 1 one_pos (le_refl 1)
  exact h.2.2.2.2 ℝ epistemicZModel""",
        r"type mismatch",
    ),
    "real_local_tomo_exact_bypass": (
        """∀ ρ₁ ρ₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ,
          realLocalTomoWindow ρ₁ = realLocalTomoWindow ρ₂ →
          realHiddenCorrelationTarget ρ₁ → realHiddenCorrelationTarget ρ₂""",
        """intro hall
  obtain ⟨x, y, hxy, hx, hy⟩ := real_local_tomography_window_fiberSplit.1
  exact hy (hall x y hxy hx)""",
        """intro ρ₁ ρ₂ hEq hT
  have h1 := real_two_qubit_y_tensor_y_blind_witness.2.1
  exact hEq""",
        r"type mismatch",
    ),
    "microcausality_signaling_bypass": (
        """∃ (ρ : DensityState (Fin 2 × Fin 2)),
          regionExpWindow bipartiteDiamondNet .right (leftBitFlipChannel.applyDensity ρ) ≠
            regionExpWindow bipartiteDiamondNet .right ρ""",
        """rintro ⟨ρ, hNe⟩
  exact hNe ((quantum_foundations_bridge_synthesis quantumDeepConfigWitness).bipartiteSpacelikeWindowAgree.2 ρ)""",
        """exact ⟨bellPhiPlus, fun hEq => by
    have hChsh := (quantum_foundations_bridge_synthesis quantumDeepConfigWitness).bipartiteSpacelikeWindowAgree.1
    exact absurd hEq hChsh⟩""",
        r"type mismatch",
    ),
    "write_closure_backedge_bypass": (
        """¬ WriteClosure indirectBackedgeGraph (fun v => v = 0) 2""",
        """intro hNot
  exact hNot three_node_backedge_vs_airgap_witness.1""",
        """exact airgap_cut_preserves_external_passthrough (G := indirectBackedgeGraph)""",
        r"type mismatch|unsolved goals",
    ),
    "tier1_evaluative_entailment_bypass": (
        """∀ (s : Tier1SpineSystem) (sig : Unit → Nat → Unit → Prop),
          Tier1SpineLaw s → Becoming.Unrestricted sig""",
        """exact (tier1_evaluative_non_entails () ()).1""",
        """intro s sig hLaw
  exact tier1_unified_master_synthesis s.cfg s.hDelta""",
        r"type mismatch",
    ),
}


def rejects(action, fragment: str) -> None:
    try:
        action()
    except RuntimeError as error:
        check.require(fragment in str(error), f"wrong rejection (expected {fragment!r}): {error}")
        return
    check.require(False, f"accepted tamper (expected {fragment!r})")


def lean_rejects(context, build: Path, path: Path, first_line: int, pattern: str) -> None:
    proc = check.lean(context, build, "--json", path)
    check.require(proc.returncode == 1 and not proc.stderr, f"unexpected Lean exit: {proc.returncode}: {proc.stderr}")
    diagnostics = [json.loads(line) for line in proc.stdout.splitlines()]
    errors = [msg for msg in diagnostics if msg["severity"] == "error"]
    check.require(
        bool(errors)
        and all(msg["pos"]["line"] >= first_line and Path(msg["fileName"]).name == path.name for msg in errors),
        f"unrelated error: {diagnostics}",
    )
    check.require(all(re.search(pattern, msg["data"], re.I | re.S) for msg in errors), f"wrong error: {errors}")


def semantic_walls(context, build: Path) -> dict[str, str]:
    path = build / "WallTest.lean"
    control = PRELUDE
    for name, (claim, counterproof, _, _) in WALLS.items():
        control += (
            f"\nnamespace {name}\ndef BadClaim : Prop := {claim}\n"
            f"example : ¬ BadClaim := by\n  {counterproof}\nend {name}\n"
        )
    path.write_text(control, encoding="utf-8")
    check.clean(check.lean(context, build, path))

    ranges = {}
    code = control
    for name, (_, _, attempt, pattern) in WALLS.items():
        code += f"\nnamespace {name}\n"
        first = code.count("\n") + 1
        code += f"example : BadClaim := by\n  {attempt}\n"
        ranges[name] = first, code.count("\n"), pattern
        code += f"end {name}\n"
    path.write_text(code, encoding="utf-8")
    proc = check.lean(context, build, "--json", path)
    check.require(proc.returncode == 1 and not proc.stderr, f"unexpected Lean exit: {proc.returncode}: {proc.stderr}")
    errors: dict[str, list[str]] = {name: [] for name in ranges}
    for line in proc.stdout.splitlines():
        msg = json.loads(line)
        check.require(
            msg["severity"] == "error" and Path(msg["fileName"]).name == path.name,
            f"unrelated wall diagnostic: {msg}",
        )
        pos = msg["pos"]["line"]
        owner = next((name for name, (first, last, _) in ranges.items() if first <= pos <= last), None)
        check.require(owner is not None, f"error outside a bypass: {msg}")
        errors[owner].append(msg["data"])
    results: dict[str, str] = {}
    for name, messages in errors.items():
        pattern = ranges[name][2]
        passed = bool(messages) and all(re.search(pattern, msg, re.I | re.S) for msg in messages)
        results[name] = "passed" if passed else f"expected {pattern!r}, got {messages}"
    return results


def run_static_controls(build: Path, base: str, modules: dict) -> dict[str, str]:
    mutation = build / "Mutation.lean"

    def scan(prefix: str = "", suffix: str = "") -> str:
        mutation.write_text(prefix + base + suffix, encoding="utf-8")
        return check.scan_source(mutation)

    def lexical() -> None:
        scan(suffix='\n/- outer /- nested -/ axiom -/\ndef quiet := "sorry -- /- \\""\n')
        for token in ("sorry", "axiom"):
            rejects(lambda: scan(suffix=f"\n-- /-\n{token} /- -/\n-- -/\n"), f"forbidden source: {token}")

    def imports() -> None:
        for injected in (
            "import UniversalKernel",
            "public\nimport /- x -/ all\nUniversalKernel.X",
            "meta import «UniversalKernel»",
        ):
            rejects(lambda: scan(prefix=injected + "\n"), "forbidden import: UniversalKernel")

    def retired_shells() -> None:
        for injected in ("import ObservationalFidelity", "import FiniteProbKrylov"):
            rejects(lambda: scan(prefix=injected + "\n"), "retired compatibility shell import")

    def hygiene() -> None:
        for term in (
            "admit",
            "unsafe",
            "@[inline, implemented_by bad]",
            '@[ extern "f" ]',
            "native_decide",
            "skipKernelTC",
            "#exit",
            "opaque",
            "partial",
            "lemma",
            "private",
            "class",
            "instance",
            "noncomputable instance",
            "@[simp] private",
        ):
            rejects(lambda: scan(suffix="\n" + term + "\n"), "forbidden source")
        rejects(
            lambda: scan(suffix="\ntheorem surplus (n : Nat) (_h : n = n) : True := trivial\n"),
            "underscore hypothesis",
        )

    def firewall_name() -> None:
        scan(suffix="\ntheorem windowed_ok : True := trivial\n")
        rejects(
            lambda: scan(suffix="\ntheorem dynamics_firewall_holds : True := trivial\n"),
            "firewall in declaration name",
        )

    def path_leak() -> None:
        rejects(lambda: scan(suffix="\n-- see " + check.PATH_LEAK + "someone/notes\n"), "absolute path leak")

    def receipt_names() -> None:
        passed = dict.fromkeys(check.MANDATORY_TAMPERS, "passed")
        check.validate_tamper_results(passed)
        passed.pop("microcausality_signaling_bypass")
        rejects(lambda: check.validate_tamper_results(passed), "tamper name mismatch")
        rejects(lambda: check.validate_tamper_results({**passed, "renamed": "passed"}), "tamper name mismatch")
        rejects(
            lambda: check.validate_tamper_results({**passed, "microcausality_signaling_bypass": "skipped"}),
            "failed tamper controls",
        )

    def receipt_mismatch() -> None:
        path = build / "tier1-unified-spine-verification.json"
        fresh = {
            "utc": "now",
            "status": "passed",
            "modules": modules,
            "counts": {"type": 1},
            "frozen": {
                "main": "a",
                "head": "b",
                "diff_main_tip": [],
                "paths": list(check.FROZEN),
                "diff_merge_base": [],
                "status": [],
            },
        }

        def verify(saved: dict) -> None:
            path.write_text(json.dumps(saved), encoding="utf-8")
            check.validate_saved_receipt(path, fresh)

        verify(
            {
                **fresh,
                "utc": "earlier",
                "frozen": {**fresh["frozen"], "main": "c", "head": "d", "diff_main_tip": ["changed"]},
            }
        )
        for key, value in [("status", "failed"), ("modules", {}), ("counts", {"type": True})]:
            rejects(lambda: verify({**fresh, key: value}), f"receipt mismatch: {key}")
        for key in ("diff_merge_base", "status", "paths"):
            rejects(
                lambda: verify({**fresh, "frozen": {**fresh["frozen"], key: ["altered"]}}),
                "receipt mismatch: frozen",
            )
        rejects(lambda: verify({**fresh, "unexpected": 1}), "receipt mismatch: field names")
        rejects(
            lambda: verify({k: v for k, v in fresh.items() if k != "counts"}),
            "receipt mismatch: field names",
        )

    cases = {
        "lexical_injection": lexical,
        "forbidden_imports": imports,
        "retired_shell_imports": retired_shells,
        "source_hygiene": hygiene,
        "firewall_decl_name": firewall_name,
        "absolute_path_leak": path_leak,
        "missing_or_renamed_tamper_receipt": receipt_names,
        "check_only_receipt_mismatch": receipt_mismatch,
    }
    results: dict[str, str] = {}
    for name, case in cases.items():
        try:
            case()
            results[name] = "passed"
        except (RuntimeError, ValueError, OSError) as error:
            results[name] = str(error)
        print(f"{name}: {results[name]}", file=sys.stderr, flush=True)
    return results


def run_tests(build: Path, context, modules: dict) -> dict[str, str]:
    base = (build / "Tier1UnifiedSpine.lean").read_text(encoding="utf-8")
    mutation = build / "Mutation.lean"

    def scan(prefix: str = "", suffix: str = "") -> str:
        mutation.write_text(prefix + base + suffix, encoding="utf-8")
        return check.scan_source(mutation)

    def warning() -> None:
        mutation.write_text(base + "\ndef warnProbe (unusedArgument : Nat) : Nat := 0\n", encoding="utf-8")
        lean_rejects(context, build, mutation, base.count("\n") + 1, r"unused variable.*unusedArgument")

    def audit_probe(source: str, expected: str) -> None:
        module = "AuditProbe"
        path = build / check.relative(module)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(source, encoding="utf-8")
        check.clean(check.lean(context, build, "-o", path.with_suffix(".olean"), path))
        entry = {"header_imports": [], "authored": {}, "other_constants": {}, "expected_theorems": []}
        rejects(
            lambda: check.audit_environment(build, context, {module: entry}, {module: {}}),
            expected,
        )

    def axiom_leak() -> None:
        path = build / "Foreign.lean"
        path.write_text("axiom foreignFact : False\n", encoding="utf-8")
        check.clean(check.lean(context, build, "-o", path.with_suffix(".olean"), path))
        audit_probe("import Foreign\ntheorem fake.proof_1 : False := foreignFact\n", "disallowed axioms: fake.proof_1")

    def char_literals() -> None:
        source = (
            "def quoteChar : Char := '\"'\n"
            "def escapedChar : Char := '\\''\n"
            "def slashChar : Char := '\\\\'\n"
            "def letter' : Char := 'a'\n"
        )
        mutation.write_text(source, encoding="utf-8")
        check.scan_source(mutation)
        check.clean(check.lean(context, build, mutation))
        rejects(lambda: scan(suffix=source + "axiom concealed : False\n"), "forbidden source: axiom")

    def headline_drift() -> None:
        contracts = check.CONTRACTS_FILE.read_text(encoding="utf-8")
        target = "rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc = (951 : ℝ) / 1000"
        replacement = "rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc = (999 : ℝ) / 1000"
        check.require(target in contracts, "headline_drift target signature missing in HeadlineContracts.lean")
        drifted = contracts.replace(target, replacement, 1)
        first_line = contracts[: contracts.index(target)].count("\n") + 1
        path = build / "DriftContracts.lean"
        path.write_text(drifted, encoding="utf-8")
        lean_rejects(context, build, path, first_line, r"type mismatch")

    def positive() -> None:
        check.require(set(modules) == set(check.EXPECTED), "missing audited module")
        for mod, entry in modules.items():
            check.require(entry["sha256"] == check.digest(check.HERE / check.relative(mod)), f"stale snapshot: {mod}")
        check.check_frozen(check.frozen_evidence())

    results = semantic_walls(context, build)
    for name, status in results.items():
        print(f"{name}: {status}", file=sys.stderr, flush=True)
    results.update(run_static_controls(build, base, modules))

    lean_cases = {
        "unused_variable_warning": warning,
        "unreferenced_axiom_leak": axiom_leak,
        "unused_kernel_premise": lambda: audit_probe(
            "theorem ignored (_h : False) : True := trivial\n",
            "unused theorem premise: ignored",
        ),
        "environment_attribute": lambda: audit_probe(
            '@[extern "untrusted"] def badFlag : Nat := 0\n',
            "forbidden constant flags: badFlag",
        ),
        "environment_extern": lambda: audit_probe(
            'def lateFlag : Nat := 0\nattribute [extern "f"] lateFlag\n',
            "forbidden constant flags: lateFlag",
        ),
        "environment_implemented_by": lambda: audit_probe(
            "def fast : Nat := 1\n@[implemented_by fast] def slow : Nat := 0\n",
            "forbidden constant flags: slow",
        ),
        "environment_unsafe": lambda: audit_probe(
            "unsafe def risky : Nat := 0\n",
            "forbidden constant flags: risky",
        ),
        "char_literal_positive_control": char_literals,
        "headline_type_drift": headline_drift,
        "positive_control": positive,
    }
    for name, case in lean_cases.items():
        try:
            case()
            results[name] = "passed"
        except (RuntimeError, ValueError, OSError) as error:
            results[name] = str(error)
        print(f"{name}: {results[name]}", file=sys.stderr, flush=True)
    return results


if __name__ == "__main__":
    if not sys.flags.optimize or not sys.flags.dont_write_bytecode:
        os.execv(sys.executable, [sys.executable, "-B", "-O", *sys.argv])
    if "--static-only" in sys.argv:
        with tempfile.TemporaryDirectory(prefix="unify1-static-tampers-") as directory:
            build = Path(directory)
            base = (check.HERE / "Tier1UnifiedSpine.lean").read_text(encoding="utf-8")
            results = run_static_controls(build, base, {check.PACKAGE: {"sha256": "0" * 64}})
        print(json.dumps(results, indent=2))
        check.validate_tamper_results(results, check.STATIC_TAMPERS)
        raise SystemExit(0)
    with tempfile.TemporaryDirectory(prefix="unify1-controls-") as directory:
        build = Path(directory)
        context = check.lean_context(build)
        results = run_tests(build, context, check.compile_and_audit(build, context))
    print(json.dumps(results, indent=2))
    check.validate_tamper_results(results, check.MANDATORY_TAMPERS)
