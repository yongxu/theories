#!/usr/bin/env python3
"""Negative tamper controls for QuantumAC0Advantage (WKST1, GU0 Track A).

Strictly `-O`-safe (zero `assert` statements). `--static-only` exercises the pure-Python lexical,
hygiene, Gate 2/3a/3b/3c/4 and receipt controls without invoking Lean. Without it, the Lean-backed
controls (semantic bypass walls, environment flags, unused premises) run single-threaded
(`-j1`, `LEAN_NUM_THREADS=1`, `BECOMING_LEAN_SLOTS=1`); that mode belongs to Phase 2.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_quantum_ac0_advantage as check  # noqa: E402

PRELUDE = """import QuantumAC0Advantage
open QuantumAC0Advantage
"""

# name: (bad claim, counterproof from the package, bypass attempt, expected error pattern)
WALLS = {
    "leaky_threshold_strict_bypass": (
        """∀ (S : LeakyStrategy (Fin 4) (Fin 4)) (resp : Fin 4 → LocalGHZ),
          leakage S ≤ Real.log (4 / 3) → winProb S (fun l i => ghzLocalWins (resp l) i) < 1""",
        """intro hall
  have h := leaky_ghz_threshold_tight
  have hlt := hall thresholdStrategy thresholdResp (le_of_eq h.1)
  rw [h.2] at hlt
  exact lt_irrefl _ hlt""",
        """intro S resp hle
  assumption""",
        r"assumption",
    ),
    "parity_shallow_tree_bypass": (
        """∃ T : DTree (Fin 3), T.depth ≤ 2 ∧
          ∀ x ∈ subcube (Finset.univ : Finset (Fin 3)) (fun _ => false), T.eval x = xorParity x""",
        """rintro ⟨T, hd, hT⟩
  have h := parity_dtree_depth_ge T _ _ hT
  rw [Finset.card_univ, Fintype.card_fin] at h
  omega""",
        """refine ⟨.leaf false, by decide, ?_⟩
  assumption""",
        r"assumption",
    ),
    "parity_narrow_dnf_bypass": (
        """∃ F : List (List (Fin 3 × Bool)), (∀ c ∈ F, c.length ≤ 2) ∧
          ∀ x ∈ subcube (Finset.univ : Finset (Fin 3)) (fun _ => false), dnfEval F x = xorParity x""",
        """rintro ⟨F, hw, hF⟩
  obtain ⟨c, hc, hle⟩ := parity_dnf_wide_term F _ ⟨0, Finset.mem_univ _⟩ _ hF
  rw [Finset.card_univ, Fintype.card_fin] at hle
  have := hw c hc
  omega""",
        """refine ⟨[], by simp, ?_⟩
  assumption""",
        r"assumption",
    ),
    "pair_gates_sharpness_bypass": (
        """∀ x : Fin 4 → Bool, hw x % 2 = 0 → ¬ PHPWins x (pairGates x)""",
        """intro hall
  exact hall (fun _ => false) (by decide) (php_pair_gates_solve _ (by decide))""",
        """intro x hx
  assumption""",
        r"assumption",
    ),
}


def rejects(action, fragment: str) -> None:
    try:
        action()
    except RuntimeError as error:
        check.require(fragment in str(error), f"wrong rejection (expected {fragment!r}): {error}")
        return
    check.require(False, f"accepted tamper (expected {fragment!r})")


def run_static_controls(build: Path, base: str, modules: dict) -> dict[str, str]:
    mutation = build / "Mutation.lean"

    def scan(prefix: str = "", suffix: str = "", mod: str | None = None) -> str:
        mutation.write_text(prefix + base + suffix, encoding="utf-8")
        return check.scan_source(mutation, mod)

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
        for decl in (
            "def leakFirewall : Nat := 0",
            "theorem collapse_firewall_bound : True := trivial",
            "abbrev FIREWALL : Nat := 1",
        ):
            rejects(lambda: scan(suffix="\n" + decl + "\n"), "firewall in declaration name")
        scan(suffix="\n-- a firewall in a comment is prose, not a name\n")

    def tuple_conjunction() -> None:
        for decl in (
            "theorem packed : 1 = 1 ∧ 2 = 2 := ⟨rfl, rfl⟩",
            "theorem packed2 : True ∧ True := by exact ⟨trivial, trivial⟩",
            "theorem packed3 : True ∧ True := by\n  refine ⟨trivial,\n    trivial⟩",
        ):
            rejects(lambda: scan(suffix="\n" + decl + "\n"), "pure tuple conjunction theorem")
        scan(suffix="\ntheorem joined (n : Nat) (hn : 1 ≤ n) : 0 < n ∧ n ≠ 0 := ⟨by omega, by omega⟩\n")

    def unused_premise_static() -> None:
        rejects(
            lambda: scan(suffix="\ntheorem ignored (n : Nat) (hidle : n = 3) : n = n := rfl\n"),
            "unused theorem premise (static)",
        )
        rejects(
            lambda: scan(suffix="\ntheorem ignored2 (p q : Prop) (hp : p) (hq : q) : p := by\n  exact hp\n"),
            "unused theorem premise (static)",
        )
        scan(suffix="\ntheorem usedImplicitly (n : Nat) (hn : 2 ≤ n) : 1 ≤ n := by\n  omega\n")

    def classical_wall() -> None:
        wall = check.PACKAGE + ".AC0SwitchingWall"
        wall_source = (check.HERE / check.relative(wall)).read_text(encoding="utf-8")

        def scan_wall(prefix: str) -> str:
            mutation.write_text(prefix + wall_source, encoding="utf-8")
            return check.scan_source(mutation, wall)

        for injected in (
            "import QuantumShallowAdvantage.ClassicalLightCone",
            "import Mathlib.Analysis.Complex.Basic",
            "import QuantumAC0Advantage.WKSTSeparation",
        ):
            rejects(lambda: scan_wall(injected + "\n"), "classical wall imports non-classical")
        scan_wall("import Mathlib.Data.Fintype.Card\n")
        rejects(lambda: scan(mod=wall), "classical wall imports non-classical")

    def users_path() -> None:
        leak = "/" + "Users" + "/someone/theories"
        rejects(lambda: scan(suffix=f"\n-- see {leak}\n"), "absolute user path leak")
        probe = build / "probe.md"
        probe.write_text(f"path {leak}\n", encoding="utf-8")
        rejects(lambda: check.check_no_user_paths([probe]), "absolute user path leak")
        probe.write_text("path experiments/quantum-ac0-lab\n", encoding="utf-8")
        check.check_no_user_paths([probe])

    def scope_gate4() -> None:
        check.check_scope(check.SCOPE)
        rejects(lambda: check.check_scope("QuantumAC0Advantage: proved things."), "scope shorter than 80")
        rejects(lambda: check.check_scope("x" * 100 + " rule 2 open"), "does not state what is proved")
        rejects(lambda: check.check_scope("proved " + "x" * 100 + " rule 2"), "does not state what is open")
        rejects(lambda: check.check_scope("proved " + "x" * 100 + " open"), "does not cite Rule 2")

    def receipt_names() -> None:
        passed = dict.fromkeys(check.MANDATORY_TAMPERS, "passed")
        check.validate_tamper_results(passed)
        passed.pop("parity_shallow_tree_bypass")
        rejects(lambda: check.validate_tamper_results(passed), "tamper name mismatch")
        rejects(lambda: check.validate_tamper_results({**passed, "renamed": "passed"}), "tamper name mismatch")
        rejects(
            lambda: check.validate_tamper_results({**passed, "parity_shallow_tree_bypass": "skipped"}),
            "failed tamper controls",
        )
        static = dict.fromkeys(check.STATIC_TAMPERS, "passed")
        check.validate_tamper_results(static, check.STATIC_TAMPERS)
        rejects(lambda: check.validate_tamper_results(static), "tamper name mismatch")

    def receipt_mismatch() -> None:
        path = build / "quantum-ac0-advantage-verification.json"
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
        "tuple_conjunction_theorem": tuple_conjunction,
        "unused_prop_premise_static": unused_premise_static,
        "classical_wall_quantum_import": classical_wall,
        "users_path_leak": users_path,
        "scope_gate4": scope_gate4,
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


def run_static_only() -> dict[str, str]:
    with tempfile.TemporaryDirectory(prefix="wkst1-static-tampers-") as directory:
        build = Path(directory)
        base = (check.HERE / "QuantumAC0Advantage.lean").read_text(encoding="utf-8")
        return run_static_controls(build, base, {check.PACKAGE: {"sha256": "0" * 64}})


# ---------------------------------------------------------------------------
# Lean-backed controls (Phase 2 only; never invoked by --static-only)
# ---------------------------------------------------------------------------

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
        code += f"example : BadClaim := by\n  unfold BadClaim\n  {attempt}\n"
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


def run_tests(build: Path, context, modules: dict) -> dict[str, str]:
    base = (build / "QuantumAC0Advantage.lean").read_text(encoding="utf-8")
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
        rejects(lambda: check.audit_environment(build, context, {module: entry}, {module: {}}), expected)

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
        results = run_static_only()
        print(json.dumps(results, indent=2))
        check.validate_tamper_results(results, check.STATIC_TAMPERS)
        raise SystemExit(0)
    with tempfile.TemporaryDirectory(prefix="wkst1-controls-") as directory:
        build = Path(directory)
        context = check.lean_context(build)
        results = run_tests(build, context, check.compile_and_audit(build, context))
    print(json.dumps(results, indent=2))
    check.validate_tamper_results(results)
