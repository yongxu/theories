#!/usr/bin/env python3
"""Negative tamper suite for `CatClosure` 0-axiom verification (Row FPC4).

Strictly `-O`-safe (zero `assert` statements; uses `unittest` assertions & `mc.require`).
Tests:
1. Axiom leak tampering (`propext`, `Classical.choice`, `Quot.sound`, `funext`, `sorryAx`)
   is rejected under `ZERO_AXIOMS`.
2. Disallowed source tokens (`sorry`, `admit`, `axiom`, `opaque`, `private`, `unsafe`) are rejected.
3. Disallowed imports (`Mathlib.*`, `Lean`, `OperationalSpace.*`, and non-Modal imports inside
   skeleton modules) and meta escape tokens (`partial`, `macro`) are rejected by `audit_source_hygiene`.
4. Unaccounted environment constant is rejected by `audit_environment`.
5. Verified receipt `cat-closure-verification.json` carries all 5 standard fields, `[]` axioms
   across ALL 5 modules and every kernel constant, and bridges to all 10 repo modules.
6. Hard Unification Gate check: every skeleton module imports ONLY `Becoming.Kernel.Modal` and
   `CatClosure.Bridges` explicitly references >= 2 existing repo modules per piece (10 total).
"""
from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import module_checker as mc  # noqa: E402
import check_cat_closure as checker  # noqa: E402


class CatClosureTamperTests(unittest.TestCase):
    def test_zero_axiom_env_rejects_standard_axioms(self) -> None:
        reg = [{"kind": "theorem", "name": "CatClosure.demo"}]
        for bad_ax in ("propext", "Classical.choice", "Quot.sound", "funext", "sorryAx"):
            env_out = (
                f"ENV_CONST\tCatClosure.demo\t[{bad_ax}]\tfalse\ttrue\tfalse\n"
                "ENV_AUDIT_DONE COUNT=1\n"
            )
            with self.assertRaises(ValueError):
                mc.audit_environment(
                    env_out,
                    reg,
                    target="CatClosure",
                    allowed_axioms=mc.ZERO_AXIOMS,
                )

    def test_disallowed_tokens_rejected(self) -> None:
        for snippet in (
            "namespace CatClosure\ntheorem bad : True := by sorry\nend CatClosure\n",
            "namespace CatClosure\ntheorem bad : True := by admit\nend CatClosure\n",
            "namespace CatClosure\naxiom bad : False\nend CatClosure\n",
            "namespace CatClosure\nopaque bad : Nat\nend CatClosure\n",
            "namespace CatClosure\nprivate theorem bad : True := trivial\nend CatClosure\n",
            "namespace CatClosure\nunsafe def bad : Nat := 0\nend CatClosure\n",
        ):
            with self.assertRaises(ValueError):
                mc.strict_scan(snippet, target="CatClosure")

    def test_import_allowlist_and_skeleton_purity_enforced(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            cases = (
                ("CatClosure.Fibration", "import Mathlib.CategoryTheory.Category.Basic\nnamespace CatClosure\nend CatClosure\n"),
                ("CatClosure.Fibration", "import Lean\nnamespace CatClosure\nend CatClosure\n"),
                ("CatClosure.Fibration", "import OperationalSpace.Base\nnamespace CatClosure\nend CatClosure\n"),
                ("CatClosure.SheafGluing", "import Becoming.Gluing\nnamespace CatClosure\nend CatClosure\n"),
                ("CatClosure.PassThroughLens", "import Becoming.SeamLoop\nnamespace CatClosure\nend CatClosure\n"),
                ("CatClosure.Bridges", "import Mathlib.Data.Real.Basic\nnamespace CatClosure\nend CatClosure\n"),
                ("CatClosure.Fibration", "import Becoming.Kernel.Modal\npartial def loop : Nat := loop\n"),
                ("CatClosure.Fibration", "import Becoming.Kernel.Modal\nmacro \"evil\" : term => `(0)\n"),
            )
            for idx, (mod_name, snippet) in enumerate(cases):
                p = Path(tmp) / f"bad_{idx}.lean"
                p.write_text(snippet, encoding="utf-8")
                with self.assertRaises(ValueError, msg=f"Expected rejection for {mod_name}: {snippet}"):
                    checker.audit_source_hygiene(p, mod_name=mod_name)

    def test_unaccounted_env_constant_rejected(self) -> None:
        reg = [{"kind": "theorem", "name": "CatClosure.ok"}]
        bad_env = (
            "ENV_CONST\tCatClosure.ok\t[]\tfalse\ttrue\tfalse\n"
            "ENV_CONST\tCatClosure.sneaky_hidden\t[]\tfalse\tfalse\tfalse\n"
            "ENV_AUDIT_DONE COUNT=2\n"
        )
        with self.assertRaises(ValueError):
            mc.audit_environment(
                bad_env,
                reg,
                target="CatClosure",
                allowed_axioms=mc.ZERO_AXIOMS,
            )

    def test_unification_gate_and_receipt_zero_axioms(self) -> None:
        receipt_path = HERE / "cat-closure-verification.json"
        self.assertTrue(receipt_path.is_file(), f"Missing receipt: {receipt_path}")
        receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
        for key in ("status", "toolchain", "utc", "source_paths", "source_sha256"):
            self.assertIn(key, receipt, f"Missing standard receipt key: {key}")
        self.assertEqual(receipt["status"], "passed")
        self.assertEqual(receipt["toolchain"], "leanprover/lean4:v4.30.0-rc2")
        self.assertEqual(receipt["environment_audit"]["axioms"], [])

        audits = receipt["per_module_environment_audit"]
        expected_mods = {
            "CatClosure",
            "CatClosure.Fibration",
            "CatClosure.SheafGluing",
            "CatClosure.PassThroughLens",
            "CatClosure.Bridges",
        }
        self.assertEqual(set(audits), expected_mods)
        for mod, audit in audits.items():
            self.assertGreater(audit["module_constants"], 0, mod)
            self.assertEqual(audit["axioms"], [], mod)
            self.assertEqual(len(audit["constant_axioms"]), audit["module_constants"], mod)
            for name, axioms in audit["constant_axioms"].items():
                self.assertEqual(axioms, [], f"{mod}: non-empty axioms on {name}: {axioms}")

        # Verify all 10 bridged repo modules appear in compile_order.
        compile_set = set(receipt["compile_order"])
        for bridged in (
            "Becoming.Kernel.Modal",
            "OpenOntology.Core",
            "OpenConcern.Core",
            "Becoming.OplaxHistory",
            "Becoming.Context",
            "Becoming.LinearGluing",
            "Becoming.Gluing",
            "Becoming.SeamLoop",
            "Becoming.OpenComposition",
            "Becoming.PassThroughDiscovery",
        ):
            self.assertIn(bridged, compile_set, f"Missing bridged module in closure: {bridged}")

        # Verify skeleton purity: each of the 3 skeleton files imports ONLY Becoming.Kernel.Modal.
        for skel in ("Fibration", "SheafGluing", "PassThroughLens"):
            text = (HERE / "CatClosure" / f"{skel}.lean").read_text(encoding="utf-8")
            imps = [
                m.group(1)
                for line in mc.strict_code_only(text).splitlines()
                if (m := checker.IMPORT_RE.match(line))
            ]
            self.assertEqual(imps, ["Becoming.Kernel.Modal"], f"Skeleton {skel} imports: {imps}")


if __name__ == "__main__":
    unittest.main()
