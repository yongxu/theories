#!/usr/bin/env python3
"""Negative tamper & receipt-integrity suite for `LightweightRuntimeTheory`.

Strictly `-B -O`-safe (zero `assert` statements; uses `unittest` assertions & AST check).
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

import verify_lrt_lean as verifier  # noqa: E402


class LRTLearnTamperTests(unittest.TestCase):
    def test_rejects_injected_axiom_lexical_and_kernel(self) -> None:
        bad_axiom_src = (
            "namespace LightweightRuntimeTheory\n"
            "axiom injected_false : False\n"
            "end LightweightRuntimeTheory\n"
        )
        with self.assertRaises(ValueError):
            verifier.audit_source_hygiene(bad_axiom_src, "TamperAxiom.lean")

        for ax in ("propext", "Classical.choice", "Quot.sound"):
            rows = [
                {
                    "module": "LightweightRuntimeTheory",
                    "name": "LightweightRuntimeTheory.lightweight_runtime_boundary_synthesis",
                    "is_theorem": True,
                    "is_unsafe": False,
                    "has_decl_range": True,
                    "axioms": [ax],
                }
            ]
            regs = {mod: [] for mod in verifier.PACKAGE_MODULES}
            regs["LightweightRuntimeTheory"] = [
                {
                    "kind": "theorem",
                    "name": "LightweightRuntimeTheory.lightweight_runtime_boundary_synthesis",
                }
            ]
            with self.assertRaises(ValueError):
                verifier.audit_environment_rows(rows, {}, regs)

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
            "namespace LightweightRuntimeTheory\ntheorem t : True := by sorry\nend LightweightRuntimeTheory\n",
            "namespace LightweightRuntimeTheory\ntheorem t : True := by admit\nend LightweightRuntimeTheory\n",
            "namespace LightweightRuntimeTheory\nunsafe def x : Nat := 0\nend LightweightRuntimeTheory\n",
            "namespace LightweightRuntimeTheory\npartial def x : Nat := x\nend LightweightRuntimeTheory\n",
            "namespace LightweightRuntimeTheory\nopaque x : Nat\nend LightweightRuntimeTheory\n",
            "namespace LightweightRuntimeTheory\nmacro \"evil\" : term => `(0)\nend LightweightRuntimeTheory\n",
            "namespace LightweightRuntimeTheory\nelab \"evil\" : term => do pure (Lean.mkNatLit 0)\nend LightweightRuntimeTheory\n",
            "namespace LightweightRuntimeTheory\nrun_cmd pure ()\nend LightweightRuntimeTheory\n",
            "namespace LightweightRuntimeTheory\ninitialize x : Nat ← pure 0\nend LightweightRuntimeTheory\n",
            "namespace LightweightRuntimeTheory\ntheorem t : 1 = 1 := by native_decide\nend LightweightRuntimeTheory\n",
            "namespace LightweightRuntimeTheory\nprivate theorem t : True := trivial\nend LightweightRuntimeTheory\n",
            "namespace LightweightRuntimeTheory\n#eval 1 + 1\nend LightweightRuntimeTheory\n",
            "namespace LightweightRuntimeTheory\ninstance : Inhabited Nat := ⟨0⟩\nend LightweightRuntimeTheory\n",
        )
        for idx, snippet in enumerate(bad_snippets):
            with self.subTest(idx=idx):
                with self.assertRaises(ValueError):
                    verifier.audit_source_hygiene(snippet, f"Tamper_{idx}.lean")

    def test_rejects_non_init_imports(self) -> None:
        bad_imports = (
            "import Mathlib.Data.Real.Basic\nnamespace LightweightRuntimeTheory\ndef ok : Nat := 0\nend LightweightRuntimeTheory\n",
            "import Lean\nnamespace LightweightRuntimeTheory\ndef ok : Nat := 0\nend LightweightRuntimeTheory\n",
            "import Std.Data.HashMap\nnamespace LightweightRuntimeTheory\ndef ok : Nat := 0\nend LightweightRuntimeTheory\n",
            "import Becoming.World\nnamespace LightweightRuntimeTheory\ndef ok : Nat := 0\nend LightweightRuntimeTheory\n",
            "import OperationalSpace.Base\nnamespace LightweightRuntimeTheory\ndef ok : Nat := 0\nend LightweightRuntimeTheory\n",
        )
        for idx, snippet in enumerate(bad_imports):
            with self.subTest(idx=idx):
                with self.assertRaises(ValueError):
                    verifier.audit_source_hygiene(snippet, f"BadImport_{idx}.lean")

    def test_rejects_firewall2_isolation_tamper_and_unaccounted_const(self) -> None:
        _, lean_bin = verifier.resolve_binaries()
        with tempfile.TemporaryDirectory() as tmp:
            build_lib = Path(tmp) / "lib" / "lean"
            pkg_lib = build_lib / "LightweightRuntimeTheory"
            pkg_lib.mkdir(parents=True, exist_ok=True)
            lean_env = dict(os.environ, LEAN_PATH=str(build_lib), LEAN_NUM_THREADS="1")
            verifier.prepare_kernel_deps(lean_bin, build_lib, lean_env)
            for mod_name in ("TieredRouting", "PredictionContract"):
                src = HERE / "LightweightRuntimeTheory" / f"{mod_name}.lean"
                out_olean = pkg_lib / f"{mod_name}.olean"
                p = subprocess.run([lean_bin, "-o", str(out_olean), str(src)], env=lean_env, text=True, capture_output=True, check=False)
                self.assertEqual(p.returncode, 0, p.stderr)

            bad_fw2 = Path(tmp) / "BreakFirewall2.lean"
            bad_fw2.write_text(
                "import LightweightRuntimeTheory.PredictionContract\n"
                "namespace LightweightRuntimeTheory\n"
                "theorem smuggle : ∀ m v, RuntimeOptimal m v → RuntimeOrientation.protectsPartners v = true := by\n"
                "  intro m v h\n"
                "  rfl\n"
                "end LightweightRuntimeTheory\n",
                encoding="utf-8",
            )
            proc = subprocess.run([lean_bin, str(bad_fw2)], env=lean_env, text=True, capture_output=True, check=False)
            self.assertNotEqual(proc.returncode, 0, "Firewall-2 smuggling must be rejected by Lean kernel")

        rows = [
            {
                "module": "LightweightRuntimeTheory",
                "name": "LightweightRuntimeTheory.ok",
                "is_theorem": True,
                "is_unsafe": False,
                "has_decl_range": True,
                "axioms": [],
            },
            {
                "module": "LightweightRuntimeTheory",
                "name": "LightweightRuntimeTheory.sneaky_unregistered",
                "is_theorem": False,
                "is_unsafe": False,
                "has_decl_range": False,
                "axioms": [],
            },
        ]
        regs = {mod: [] for mod in verifier.PACKAGE_MODULES}
        regs["LightweightRuntimeTheory"] = [{"kind": "theorem", "name": "LightweightRuntimeTheory.ok"}]
        with self.assertRaises(ValueError):
            verifier.audit_environment_rows(rows, {}, regs)

    def test_zero_bare_asserts_in_python_scripts(self) -> None:
        for py_path in (HERE / "verify_lrt_lean.py", HERE / "test_lrt_lean_tampers.py"):
            tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(assert_nodes, [], f"Bare assert found in {py_path.name}")

    def test_receipt_integrity_and_zero_axioms(self) -> None:
        receipt_path = HERE / "lightweight-runtime-theory-verification.json"
        self.assertTrue(receipt_path.is_file(), f"Missing receipt: {receipt_path}")
        receipt = json.loads(receipt_path.read_text(encoding="utf-8"))

        self.assertEqual(receipt["status"], "passed")
        self.assertEqual(receipt["package"], "LightweightRuntimeTheory")
        self.assertEqual(receipt["toolchain"], "leanprover/lean4:v4.30.0-rc2")
        self.assertTrue(receipt["init_only"])
        self.assertFalse(receipt["mathlib"])
        self.assertTrue(receipt.get("tampers_checked"))
        self.assertEqual(receipt["axioms"], [])
        self.assertEqual(receipt["environment_audit"]["axioms"], [])
        self.assertTrue(receipt["environment_audit"]["all_constants_zero_axioms"])

        src_paths = receipt["source_paths"]
        for mod, expected_sha in receipt["source_sha256"].items():
            self.assertIn(mod, src_paths, f"Missing source_paths entry for {mod}")
            actual_sha = verifier.sha256_file(verifier.LEAN_ROOT / src_paths[mod])
            self.assertEqual(actual_sha, expected_sha, f"SHA-256 mismatch on {mod} ({src_paths[mod]})")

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
