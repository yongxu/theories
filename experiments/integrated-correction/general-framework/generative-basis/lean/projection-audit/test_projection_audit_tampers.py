#!/usr/bin/env python3
"""Negative tamper suite for `ProjectionAudit` 0-axiom verification (Row PRC3).

Strictly `-O`-safe (zero `assert` statements; uses `unittest` assertions & `require`).
Tests:
1. Axiom leak tampering (`propext`, `Classical.choice`, `Quot.sound`) is rejected under `ZERO_AXIOMS`.
2. Disallowed source tokens (`sorry`, `axiom`, `partial`, `unsafe`, `private`, `macro`) are rejected.
3. Disallowed import (`Mathlib.Data.Real.Basic`, `Lean`) is rejected by `audit_source_hygiene`.
4. Unaccounted environment constant is rejected by `audit_environment`.
5. Verified receipt `projection-audit-verification.json` carries all 5 standard fields and `[]` axioms
   across all 5 modules.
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
import check_projection_audit as checker  # noqa: E402


class ProjectionAuditTamperTests(unittest.TestCase):
    def test_zero_axiom_env_rejects_standard_axioms(self) -> None:
        reg = [{"kind": "theorem", "name": "ProjectionAudit.demo"}]
        for bad_ax in ("propext", "Classical.choice", "Quot.sound", "funext"):
            env_out = (
                f"ENV_CONST\tProjectionAudit.demo\t[{bad_ax}]\tfalse\ttrue\tfalse\n"
                "ENV_AUDIT_DONE COUNT=1\n"
            )
            with self.assertRaises(ValueError):
                mc.audit_environment(
                    env_out,
                    reg,
                    target="ProjectionAudit",
                    allowed_axioms=mc.ZERO_AXIOMS,
                )

    def test_disallowed_tokens_rejected(self) -> None:
        for snippet in (
            "namespace ProjectionAudit\ntheorem bad : True := by sorry\nend ProjectionAudit\n",
            "namespace ProjectionAudit\naxiom bad : False\nend ProjectionAudit\n",
            "namespace ProjectionAudit\nprivate theorem bad : True := trivial\nend ProjectionAudit\n",
            "namespace ProjectionAudit\nunsafe def bad : Nat := 0\nend ProjectionAudit\n",
        ):
            with self.assertRaises(ValueError):
                mc.strict_scan(snippet, target="ProjectionAudit")

    def test_extra_meta_and_import_allowlist_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            for idx, snippet in enumerate((
                "import Mathlib.Data.Real.Basic\nnamespace ProjectionAudit\nend ProjectionAudit\n",
                "import Lean\nnamespace ProjectionAudit\nend ProjectionAudit\n",
                "import Becoming.Kernel.Modal\npartial def loop : Nat := loop\n",
                "import Becoming.Kernel.Modal\nmacro \"evil\" : term => `(0)\n",
            )):
                p = Path(tmp) / f"bad_{idx}.lean"
                p.write_text(snippet, encoding="utf-8")
                with self.assertRaises(ValueError):
                    checker.audit_source_hygiene(p)

    def test_unaccounted_env_constant_rejected(self) -> None:
        reg = [{"kind": "theorem", "name": "ProjectionAudit.ok"}]
        bad_env = (
            "ENV_CONST\tProjectionAudit.ok\t[]\tfalse\ttrue\tfalse\n"
            "ENV_CONST\tProjectionAudit.sneaky_hidden\t[]\tfalse\tfalse\tfalse\n"
            "ENV_AUDIT_DONE COUNT=2\n"
        )
        with self.assertRaises(ValueError):
            mc.audit_environment(
                bad_env,
                reg,
                target="ProjectionAudit",
                allowed_axioms=mc.ZERO_AXIOMS,
            )

    def test_receipt_standard_fields_and_zero_axioms(self) -> None:
        receipt_path = HERE / "projection-audit-verification.json"
        self.assertTrue(receipt_path.is_file(), f"Missing receipt: {receipt_path}")
        receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
        for key in ("status", "toolchain", "utc", "source_paths", "source_sha256"):
            self.assertIn(key, receipt, f"Missing standard receipt key: {key}")
        self.assertEqual(receipt["status"], "passed")
        self.assertEqual(receipt["toolchain"], "leanprover/lean4:v4.30.0-rc2")
        self.assertEqual(receipt["environment_audit"]["axioms"], [])
        audits = receipt["per_module_environment_audit"]
        self.assertEqual(set(audits), {"ProjectionAudit"} | {"ProjectionAudit." + part for part in
                         ("Core", "SeamAndTurn", "TwoProjections", "Instances")})
        for module, audit in audits.items():
            self.assertGreater(audit["module_constants"], 0, module)
            self.assertEqual(audit["axioms"], [], module)
            self.assertEqual(len(audit["constant_axioms"]), audit["module_constants"], module)
            for name, axioms in audit["constant_axioms"].items():
                self.assertEqual(axioms, [], name)
        self.assertEqual(len(receipt["modules"]), 5)
        for mod in receipt["modules"]:
            self.assertTrue(mod["kernel_checked"])
            for decl, axs in mod["axiom_dependencies"].items():
                self.assertEqual(axs, [], f"Non-empty axioms on {decl}: {axs}")


if __name__ == "__main__":
    unittest.main()
