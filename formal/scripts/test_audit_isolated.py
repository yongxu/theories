#!/usr/bin/env python3
"""Planted faults for audit_isolated.py. The Lean cases need the pinned toolchain, not a Dao build."""
from __future__ import annotations

import contextlib
import io
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import audit_isolated as audit  # noqa: E402

FORMAL = HERE.parent
LAYERS = """\
[policy]
zero_axiom_prefixes = ["Dao.Core"]
exclude_zero_axiom = ["Dao.Core.Meta"]
quarantined_modules = ["Dao.Alignment.Quarantined.Old"]

[[declaration_contracts]]
name = "Dao.Core.Good.fine"
max_axioms = []

[[declaration_contracts]]
name = "Dao.Analysis.Far.away"
max_axioms = ["propext"]
"""


class Fixture(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.formal = Path(tmp.name).resolve() / "formal"
        self.lib = Path(tmp.name).resolve() / "lib"
        shutil.copy(FORMAL / "lean-toolchain", self.write("lean-toolchain", ""))
        shutil.copy(FORMAL / "Dao/Test/Audit.lean", self.write("Dao/Test/Audit.lean", ""))
        self.write("layers.toml", LAYERS)
        self.write("Dao/Core/Meta.lean", "import Lean\ndef Dao.Core.Meta.tool : Nat := 0\n")
        self.write("Dao/Core/Good.lean", "theorem Dao.Core.Good.fine : True := trivial\n")
        self.write("Dao/Alignment/Quarantined/Old.lean", "def Dao.Alignment.Quarantined.Old.x : Nat := 0\n")

    def write(self, rel: str, text: str) -> Path:
        path = self.formal / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        return path

    def run_main(self, *args: str) -> tuple[int, str]:
        with contextlib.redirect_stdout(io.StringIO()) as out, contextlib.redirect_stderr(out):
            code = audit.main(["--formal", str(self.formal), *args])
        return code, out.getvalue()


class SelectionTests(Fixture):
    def test_driver_imports_every_module_and_names_what_it_leaves_out(self) -> None:
        code, driver = self.run_main("--print-driver")
        self.assertEqual(code, 0, driver)
        for module in ("Dao.Test.Audit", "Dao.Core.Good", "Dao.Core.Meta", "Dao.Alignment.Quarantined.Old"):
            self.assertIn(f"import {module}\n", driver)
        self.assertIn("Dao.Core.Good.fine", driver)
        self.assertNotIn("Dao.Analysis.Far", driver)
        self.assertIn("run_cmd Dao.Test.Audit.audit policy", driver)

    def test_import_from_outside_the_isolated_package_fails(self) -> None:
        for outside in ("Mathlib.Data.Nat.Basic", "Dao.Analysis.Far"):
            with self.subTest(outside=outside):
                self.write("Dao/Core/Good.lean", f"import {outside}\n")
                code, said = self.run_main("--print-driver")
                self.assertEqual(code, 1)
                self.assertIn(outside, said)

    def test_missing_source_or_empty_prefix_fails(self) -> None:
        (self.formal / "Dao/Alignment/Quarantined/Old.lean").unlink()
        self.assertEqual(self.run_main("--print-driver")[0], 1)
        self.write("layers.toml", LAYERS.replace('["Dao.Core"]', '["Dao.Gone"]').replace(
            '["Dao.Alignment.Quarantined.Old"]', "[]"))
        code, said = self.run_main("--print-driver")
        self.assertEqual(code, 1)
        self.assertIn("Dao.Gone", said)

    def test_a_clean_exit_without_the_full_count_fails(self) -> None:
        line = "sweep PASS: strictZero={}, legacyInjEq=0 (x), quarantined=1, meta=1, stdAxioms=0, contracts=1, modules={}."
        self.assertIsNone(audit.read_result(0, line.format(5, 3), 3, 1))
        self.assertIsNotNone(audit.read_result(0, "", 3, 1))
        self.assertIsNotNone(audit.read_result(0, line.format(0, 3), 3, 1))
        self.assertIsNotNone(audit.read_result(0, line.format(5, 2), 3, 1))
        self.assertIsNotNone(audit.read_result(0, line.format(5, 3), 3, 2))
        self.assertIsNotNone(audit.read_result(1, line.format(5, 3), 3, 1))


class LeanTests(Fixture):
    """Needs `lean`. Without it these fail: a skipped audit test would look like a passed one."""

    def compile_all(self) -> None:
        env = {**os.environ, "LEAN_PATH": str(self.lib)}
        for module in ("Test/Audit", "Core/Meta", "Core/Good", "Alignment/Quarantined/Old"):
            target = self.lib / f"Dao/{module}.olean"
            target.parent.mkdir(parents=True, exist_ok=True)
            run = subprocess.run(
                ["lean", "-R", str(self.formal), "-o", str(target), str(self.formal / f"Dao/{module}.lean")],
                cwd=self.formal, env=env, capture_output=True, text=True, timeout=120, check=False,
            )
            if run.returncode:
                self.fail(run.stdout + run.stderr)

    def test_clean_tree_passes_and_planted_axioms_fail(self) -> None:
        self.compile_all()
        code, said = self.run_main("--lean-path", str(self.lib))
        self.assertEqual(code, 0, said)
        self.assertIn("PASS (3 modules, 1 contracts)", said)
        self.assertIn("Dao.Analysis.Far.away", said)

        good = self.formal / "Dao/Core/Good.lean"
        clean = good.read_text(encoding="utf-8")
        old = self.formal / "Dao/Alignment/Quarantined/Old.lean"
        old_clean = old.read_text(encoding="utf-8")
        for path, base, planted, expected in (
            (good, clean, "theorem Dao.Core.Good.leak : True = True := propext Iff.rfl\n", "Strict-#[] violation"),
            (good, clean, "theorem Dao.Core.Good.hole : 1 = 2 := sorry\n", "sorryAx violation"),
            (old, old_clean, "theorem Dao.Alignment.Quarantined.Old.leak : True = True := propext Iff.rfl\n",
             "Quarantined strict-#[] violation"),
        ):
            with self.subTest(expected=expected):
                path.write_text(base + planted, encoding="utf-8")
                self.compile_all()
                code, said = self.run_main("--lean-path", str(self.lib))
                self.assertEqual(code, 1, said)
                self.assertIn(expected, said)
                path.write_text(base, encoding="utf-8")

    def test_a_module_that_was_not_compiled_fails(self) -> None:
        self.compile_all()
        self.write("Dao/Core/Forgotten.lean", "def Dao.Core.Forgotten.x : Nat := 0\n")
        code, said = self.run_main("--lean-path", str(self.lib))
        self.assertEqual(code, 1)
        self.assertIn("Forgotten", said)


if __name__ == "__main__":
    unittest.main()
