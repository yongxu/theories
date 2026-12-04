#!/usr/bin/env python3
"""Negative tamper & receipt-integrity suite for `CognitiveGrammarAlignment`.

Strictly `-B -O`-safe (zero `assert` statements; uses `unittest` assertions & AST check).
Tests:
1. Injecting `axiom` (lexical rejection + live Lean kernel `collectAxioms` rejection on `propext`,
   `Classical.choice`, `Quot.sound`).
2. Injecting `sorry` and escape tokens (`admit`, `unsafe`, `partial`, `opaque`, `macro`, `elab`,
   `run_cmd`, `initialize`, `native_decide`, `private`, `#eval`, unnamed `instance`).
3. Non-`Init` imports (`Mathlib`, `Lean`, `Std`, `Becoming`) rejected by `audit_source_hygiene`.
4. Breaking Firewall-2 isolation (attempting to entail `NormativeOrientation.keepsFutureOpen` from
   `ExactGrammarLaw` without `sorry` fails Lean kernel typechecking, and with `sorry` is blocked
   by source hygiene; plus unaccounted kernel constant rejection).
5. AST check confirming zero bare `assert` statements in `verify_cga_lean.py` and this suite.
6. Live verification receipt `cga-lean-verification.json` integrity, SHA-256 parity, and 0 axioms.
"""
from __future__ import annotations

import ast
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify_cga_lean as verifier  # noqa: E402


class CGALeanTamperTests(unittest.TestCase):
    def test_rejects_injected_axiom_lexical_and_kernel(self) -> None:
        bad_axiom_src = (
            "namespace CognitiveGrammarAlignment\n"
            "axiom injected_false : False\n"
            "end CognitiveGrammarAlignment\n"
        )
        with self.assertRaises(ValueError):
            verifier.audit_source_hygiene(bad_axiom_src, "TamperAxiom.lean")

        for ax in ("propext", "Classical.choice", "Quot.sound"):
            rows = [
                {
                    "module": "CognitiveGrammarAlignment",
                    "name": "CognitiveGrammarAlignment.cognitive_grammar_alignment_unified_synthesis",
                    "is_theorem": True,
                    "is_unsafe": False,
                    "has_decl_range": True,
                    "axioms": [ax],
                }
            ]
            regs = {mod: [] for mod in verifier.PACKAGE_MODULES}
            regs["CognitiveGrammarAlignment"] = [
                {
                    "kind": "theorem",
                    "name": "CognitiveGrammarAlignment.cognitive_grammar_alignment_unified_synthesis",
                }
            ]
            with self.assertRaises(ValueError):
                verifier.audit_environment_rows(rows, {}, regs)

        # Also test live Lean kernel collectAxioms catching propext on a real compiled snippet
        _, lean_bin = verifier.resolve_binaries()
        with tempfile.TemporaryDirectory() as tmp:
            tpath = Path(tmp) / "PropextLeak.lean"
            tpath.write_text(
                "import Lean\n"
                "theorem leak (P Q : Prop) (h : P ↔ Q) : P = Q := propext h\n"
                "open Lean in\n"
                "#eval show Meta.MetaM Unit from do\n"
                "  let axs ← collectAxioms `leak\n"
                "  IO.println s!\"AXS={axs.toList}\"\n",
                encoding="utf-8",
            )
            proc = subprocess.run([lean_bin, str(tpath)], text=True, capture_output=True, check=False)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertIn("AXS=[propext]", proc.stdout)

    def test_rejects_injected_sorry_and_escape_tokens(self) -> None:
        bad_snippets = (
            "namespace CognitiveGrammarAlignment\ntheorem t : True := by sorry\nend CognitiveGrammarAlignment\n",
            "namespace CognitiveGrammarAlignment\ntheorem t : True := by admit\nend CognitiveGrammarAlignment\n",
            "namespace CognitiveGrammarAlignment\nunsafe def x : Nat := 0\nend CognitiveGrammarAlignment\n",
            "namespace CognitiveGrammarAlignment\npartial def x : Nat := x\nend CognitiveGrammarAlignment\n",
            "namespace CognitiveGrammarAlignment\nopaque x : Nat\nend CognitiveGrammarAlignment\n",
            "namespace CognitiveGrammarAlignment\nmacro \"evil\" : term => `(0)\nend CognitiveGrammarAlignment\n",
            "namespace CognitiveGrammarAlignment\nelab \"evil\" : term => do pure (Lean.mkNatLit 0)\nend CognitiveGrammarAlignment\n",
            "namespace CognitiveGrammarAlignment\nrun_cmd pure ()\nend CognitiveGrammarAlignment\n",
            "namespace CognitiveGrammarAlignment\ninitialize x : Nat ← pure 0\nend CognitiveGrammarAlignment\n",
            "namespace CognitiveGrammarAlignment\ntheorem t : 1 = 1 := by native_decide\nend CognitiveGrammarAlignment\n",
            "namespace CognitiveGrammarAlignment\nprivate theorem t : True := trivial\nend CognitiveGrammarAlignment\n",
            "namespace CognitiveGrammarAlignment\n#eval 1 + 1\nend CognitiveGrammarAlignment\n",
            "namespace CognitiveGrammarAlignment\ninstance : Inhabited Nat := ⟨0⟩\nend CognitiveGrammarAlignment\n",
        )
        for idx, snippet in enumerate(bad_snippets):
            with self.subTest(idx=idx):
                with self.assertRaises(ValueError):
                    verifier.audit_source_hygiene(snippet, f"Tamper_{idx}.lean")

        # Comments and string literals mentioning forbidden words must be ignored cleanly
        clean_with_comments = (
            "/- nested /- sorry axiom -/ comment -/\n"
            "-- sorry partial unsafe\n"
            "namespace CognitiveGrammarAlignment\n"
            "def note : String := \"sorry axiom unsafe\"\n"
            "end CognitiveGrammarAlignment\n"
        )
        decls = verifier.audit_source_hygiene(clean_with_comments, "CleanComments.lean")
        self.assertEqual(decls, [{"kind": "def", "name": "CognitiveGrammarAlignment.note"}])

    def test_rejects_non_init_imports(self) -> None:
        bad_imports = (
            "import Mathlib.Data.Real.Basic\nnamespace CognitiveGrammarAlignment\ndef ok : Nat := 0\nend CognitiveGrammarAlignment\n",
            "import Lean\nnamespace CognitiveGrammarAlignment\ndef ok : Nat := 0\nend CognitiveGrammarAlignment\n",
            "import Std.Data.HashMap\nnamespace CognitiveGrammarAlignment\ndef ok : Nat := 0\nend CognitiveGrammarAlignment\n",
            "import Becoming.Kernel.Modal\nnamespace CognitiveGrammarAlignment\ndef ok : Nat := 0\nend CognitiveGrammarAlignment\n",
            "import SymbolicFlow\nnamespace CognitiveGrammarAlignment\ndef ok : Nat := 0\nend CognitiveGrammarAlignment\n",
        )
        for idx, snippet in enumerate(bad_imports):
            with self.subTest(idx=idx):
                with self.assertRaises(ValueError):
                    verifier.audit_source_hygiene(snippet, f"BadImport_{idx}.lean")

    def test_rejects_firewall2_isolation_tamper_and_unaccounted_const(self) -> None:
        # 1. Attempting to entail normative Orientation from ExactGrammarLaw fails Lean typechecking
        build_lib = HERE / ".lake" / "build" / "lib" / "lean"
        self.assertTrue(build_lib.is_dir(), "Run verify_cga_lean.py before tamper tests")
        _, lean_bin = verifier.resolve_binaries()
        lean_env = dict(os.environ, LEAN_PATH=str(build_lib))
        with tempfile.TemporaryDirectory() as tmp:
            bad_fw2 = Path(tmp) / "BreakFirewall2.lean"
            bad_fw2.write_text(
                "import CognitiveGrammarAlignment.Firewalls\n"
                "namespace CognitiveGrammarAlignment\n"
                "theorem smuggle : ∀ s v, ExactGrammarLaw s v → NormativeOrientation.keepsFutureOpen v = true := by\n"
                "  intro s v h\n"
                "  rfl\n"
                "end CognitiveGrammarAlignment\n",
                encoding="utf-8",
            )
            proc = subprocess.run([lean_bin, str(bad_fw2)], env=lean_env, text=True, capture_output=True, check=False)
            self.assertNotEqual(proc.returncode, 0, "Firewall-2 smuggling must be rejected by Lean kernel")

            # Bypassing via sorry is rejected by source hygiene
            bad_fw2_sorry = bad_fw2.read_text(encoding="utf-8").replace("  intro s v h\n  rfl", "  sorry")
            with self.assertRaises(ValueError):
                verifier.audit_source_hygiene(bad_fw2_sorry, "BreakFirewall2Sorry.lean")

        # 2. Unaccounted kernel constant is rejected by environment reconciliation
        rows = [
            {
                "module": "CognitiveGrammarAlignment",
                "name": "CognitiveGrammarAlignment.ok",
                "is_theorem": True,
                "is_unsafe": False,
                "has_decl_range": True,
                "axioms": [],
            },
            {
                "module": "CognitiveGrammarAlignment",
                "name": "CognitiveGrammarAlignment.sneaky_unregistered",
                "is_theorem": False,
                "is_unsafe": False,
                "has_decl_range": False,
                "axioms": [],
            },
        ]
        regs = {mod: [] for mod in verifier.PACKAGE_MODULES}
        regs["CognitiveGrammarAlignment"] = [{"kind": "theorem", "name": "CognitiveGrammarAlignment.ok"}]
        with self.assertRaises(ValueError):
            verifier.audit_environment_rows(rows, {}, regs)

    def test_zero_bare_asserts_in_python_scripts(self) -> None:
        for py_path in (HERE / "verify_cga_lean.py", HERE / "test_cga_lean_tampers.py"):
            tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(assert_nodes, [], f"Bare assert found in {py_path.name}")

    def test_receipt_integrity_and_zero_axioms(self) -> None:
        receipt_path = HERE / "cga-lean-verification.json"
        self.assertTrue(receipt_path.is_file(), f"Missing receipt: {receipt_path}")
        receipt = json.loads(receipt_path.read_text(encoding="utf-8"))

        self.assertEqual(receipt["status"], "passed")
        self.assertEqual(receipt["package"], "CognitiveGrammarAlignment")
        self.assertEqual(receipt["toolchain"], "leanprover/lean4:v4.30.0-rc2")
        self.assertTrue(receipt["init_only"])
        self.assertFalse(receipt["mathlib"])
        self.assertEqual(receipt["axioms"], [])
        self.assertEqual(receipt["environment_audit"]["axioms"], [])
        self.assertTrue(receipt["environment_audit"]["all_constants_zero_axioms"])

        for rel_path, expected_sha in receipt["source_sha256"].items():
            actual_sha = verifier.sha256_file(HERE / rel_path)
            self.assertEqual(actual_sha, expected_sha, f"SHA-256 mismatch on {rel_path}")

        per_mod = receipt["per_module_environment_audit"]
        self.assertEqual(set(per_mod.keys()), set(verifier.PACKAGE_MODULES))
        all_theorems: set[str] = set()
        for mod, entry in per_mod.items():
            self.assertEqual(entry["axioms"], [], mod)
            self.assertGreater(entry["module_constants"], 0, mod)
            self.assertEqual(len(entry["constant_axioms"]), entry["module_constants"], mod)
            for cname, axs in entry["constant_axioms"].items():
                self.assertEqual(axs, [], f"{mod}::{cname} has non-empty axioms: {axs}")
            all_theorems.update(entry["theorems"])

        for req_thm in verifier.REQUIRED_HEADLINE_THEOREMS:
            self.assertIn(req_thm, all_theorems)


if __name__ == "__main__":
    unittest.main()
