#!/usr/bin/env python3
"""Run lexical, axiom, environment, and hypothesis-dropping tamper controls on fresh CrossScaleUnification artifacts.

Strictly `-O`-safe (zero `assert` statements), single-threaded (`-j1`, `LEAN_NUM_THREADS=1`,
`BECOMING_LEAN_SLOTS=1`). Supports `--static-only` to exercise pure-Python lexical/hygiene/receipt
controls without invoking Lean.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import sys
import tempfile

sys.dont_write_bytecode = True
import check_cross_scale_unification as check

PRELUDE = """import CrossScaleUnification
open CrossScaleUnification

def probeCircuit : QuantumShallowAdvantage.ClassicalCircuit (Fin 2) 1 (Fin 1) 0 :=
  .base (fun _ => 0)
"""

WALLS = {
    "strong_equals_composed_bypass": (
        """∀ u v : CompositionalDepth.Word 2, CompositionalDepth.andTwo u = CompositionalDepth.andTwo v →
          u ⟨1, by decide⟩ = true → v ⟨1, by decide⟩ = true""",
        """intro hall
  obtain ⟨x, y, hxy, hx, hy⟩ := sc2_witness_splits_andTwo_fiber
  exact hy (hall x y hxy hx)""",
        """intro u v huv hu
  exact hu""",
        r"type mismatch",
    ),
    "conditioning_bound_bypass": (
        """ProbabilityCore.klDiv (Finset.univ : Finset Bool) (fun b => if b = true then (1 : ℝ) else 0)
          (fun _ => (1 : ℝ) / 2) < Real.log 2""",
        """intro hlt
  have h := kl_dirac_eq_log_inv_mass (Finset.univ : Finset Bool) (fun _ => (1 : ℝ) / 2)
    (Finset.mem_univ true) (by norm_num)
  unfold BadClaim at hlt
  rw [h] at hlt
  norm_num at hlt""",
        """unfold BadClaim
  linarith""",
        r"linarith failed",
    ),
    "light_cone_exact_bypass": (
        """∀ z : Fin 2 → Bool, probeCircuit.eval z 0 = true ↔ z 1 = true""",
        """intro hall
  unfold BadClaim at hall
  exact lightCone_blind_to_split_target probeCircuit 0
    (T := fun z : Fin 2 → Bool => z 1 = true)
    (x := fun _ => true)
    (x' := fun i => i.val == 0)
    (fun i hi => by
      simp [probeCircuit, QuantumShallowAdvantage.ClassicalCircuit.lightCone] at hi
      subst hi
      rfl)
    rfl (by decide) hall""",
        """unfold BadClaim
  intro z
  exact Iff.rfl""",
        r"type mismatch",
    ),
    "split_divergence_bypass": (
        """∀ μ : Bool → ℝ, ProbabilityCore.DonskerVaradhan.IsFullSupportPrior Finset.univ μ →
          ProbabilityCore.klDiv (Finset.univ.image (fun _ : Bool => ()))
            (ProbabilityCore.RelativeEntropyDPI.push Finset.univ (fun _ : Bool => ()) μ)
            (ProbabilityCore.RelativeEntropyDPI.push Finset.univ (fun _ : Bool => ()) (fun _ => (1 : ℝ) / 2)) = 0 →
          ProbabilityCore.klDiv (Finset.univ.image id)
            (ProbabilityCore.RelativeEntropyDPI.push Finset.univ id μ)
            (ProbabilityCore.RelativeEntropyDPI.push Finset.univ id (fun _ => (1 : ℝ) / 2)) = 0""",
        """intro hall
  unfold BadClaim at hall
  have hν : ProbabilityCore.DonskerVaradhan.IsFullSupportPrior (Finset.univ : Finset Bool)
      (fun _ => (1 : ℝ) / 2) := ⟨fun _ _ => by norm_num, by norm_num⟩
  obtain ⟨μ, hμ, h0, hpos⟩ := fiberSplit_kl_witness (Finset.univ.image (fun _ : Bool => ()))
    (fun _ : Bool => ()) id (fun _ => (1 : ℝ) / 2) hν ⟨true, false, rfl, rfl, by decide⟩
  exact absurd (hall μ hμ h0) hpos.ne'""",
        """unfold BadClaim
  intro μ hμ h0
  exact h0""",
        r"type mismatch",
    ),
    "mean_width_disjoint_bypass": (
        """∀ A B : Finset (Fin 2 → ℝ),
          meanWidth geomDirs (A ∪ B) + meanWidth geomDirs (A ∩ B) ≤
            meanWidth geomDirs A + meanWidth geomDirs B""",
        """intro hall
  exact not_lt_of_ge (hall disjHullA disjHullB) meanWidth_disjoint_hull_breaks_submodularity.2""",
        """unfold BadClaim
  exact fun A B => meanWidth_intersecting_hull_submodular geomDirs A B""",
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
        for mword in ("-- budget check", "def sampleCost : Nat := 0 -- cost"):
            rejects(lambda: scan(suffix="\n" + mword + "\n"), "forbidden market word")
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
        passed.pop("strong_equals_composed_bypass")
        rejects(lambda: check.validate_tamper_results(passed), "tamper name mismatch")
        rejects(lambda: check.validate_tamper_results({**passed, "renamed": "passed"}), "tamper name mismatch")
        rejects(
            lambda: check.validate_tamper_results({**passed, "strong_equals_composed_bypass": "skipped"}),
            "failed tamper controls",
        )

    def receipt_mismatch() -> None:
        path = build / "cross-scale-unification-verification.json"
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
    base = (build / "CrossScaleUnification.lean").read_text(encoding="utf-8")
    mutation = build / "Mutation.lean"

    def scan(prefix: str = "", suffix: str = "") -> str:
        mutation.write_text(prefix + base + suffix, encoding="utf-8")
        return check.scan_source(mutation)

    def warning() -> None:
        mutation.write_text(base + "\ndef warnProbe (unusedArgument : Nat) : Nat := 0\n", encoding="utf-8")
        lean_rejects(context, build, mutation, base.count("\n") + 1, r"unused variable.*unusedArgument")

    def audit_probe(source: str, expected: str, zero_axiom: bool = False) -> None:
        module = "AuditProbe"
        path = build / check.relative(module)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(source, encoding="utf-8")
        check.clean(check.lean(context, build, "-o", path.with_suffix(".olean"), path))
        entry = {"header_imports": [], "authored": {}, "other_constants": {}, "expected_theorems": []}
        zero_mods = frozenset([module]) if zero_axiom else frozenset()
        rejects(
            lambda: check.audit_environment(build, context, {module: entry}, {module: {}}, zero_mods),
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
        "zero_axiom_propext_leak": lambda: audit_probe(
            "import Init\ntheorem leaky (p q : Prop) (h : p ↔ q) : p = q := propext h\n",
            "disallowed axioms: leaky",
            zero_axiom=True,
        ),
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
        with tempfile.TemporaryDirectory(prefix="csu1-static-tampers-") as directory:
            build = Path(directory)
            base = (check.HERE / "CrossScaleUnification.lean").read_text(encoding="utf-8")
            results = run_static_controls(build, base, {check.PACKAGE: {"sha256": "0" * 64}})
        print(json.dumps(results, indent=2))
        failed = {k: v for k, v in results.items() if v != "passed"}
        if failed:
            print(f"static tamper failures: {failed}", file=sys.stderr)
        raise SystemExit(int(bool(failed)))
    with tempfile.TemporaryDirectory(prefix="csu1-controls-") as directory:
        build = Path(directory)
        context = check.lean_context(build)
        results = run_tests(build, context, check.compile_and_audit(build, context))
    print(json.dumps(results, indent=2))
    check.validate_tamper_results(results)
