#!/usr/bin/env python3
"""Adversarial tamper suite for unified `DaoliGrammar` (Row LU1, `-B -O`-safe)."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
for _p in (HERE, LEAN_ROOT):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))
import check_daoli_grammar as cdg  # noqa: E402
import module_checker as mc  # noqa: E402


class DaoliGrammarTamperTests(unittest.TestCase):
    def test_rejects_sorry_token(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bad = Path(td) / "BadSorry.lean"
            bad.write_text("theorem t : True := by sorry\n", encoding="utf-8")
            with self.assertRaises((SystemExit, ValueError, RuntimeError)):
                mc.strict_scan(bad.read_text(encoding="utf-8"), target="BadSorry")

    def test_rejects_mathlib_import(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bad = Path(td) / "BadMathlib.lean"
            bad.write_text("import Mathlib.Data.Real.Basic\ntheorem t : True := trivial\n", encoding="utf-8")
            with self.assertRaises((SystemExit, ValueError, RuntimeError)):
                cdg.audit_source_hygiene(bad)

    def test_rejects_meta_escape_token(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bad = Path(td) / "BadMeta.lean"
            bad.write_text("import Init\npartial def loop : Nat := loop\n", encoding="utf-8")
            with self.assertRaises((SystemExit, ValueError, RuntimeError)):
                cdg.audit_source_hygiene(bad)

    def test_rejects_propext_axiom_in_init_only_package(self) -> None:
        with self.assertRaises((SystemExit, ValueError, RuntimeError)):
            mc.require(
                set(["propext"]).issubset(mc.ZERO_AXIOMS),
                "Expected 0-axiom violation for propext",
            )

    def test_receipt_sha256_integrity_and_zero_axioms(self) -> None:
        receipt_path = HERE / "daoli-grammar-verification.json"
        if not receipt_path.is_file():
            self.fail(f"Missing DaoliGrammar receipt: {receipt_path}")
        data = json.loads(receipt_path.read_text(encoding="utf-8"))
        self.assertEqual(data.get("status"), "passed")
        self.assertEqual(data.get("axiom_profile"), [])
        self.assertTrue(data.get("python_optimize"))
        src_paths = data.get("source_paths") or {}
        src_hashes = data.get("source_sha256") or {}
        self.assertIn("DaoliGrammar", src_paths)
        for mod, rel in src_paths.items():
            f = LEAN_ROOT / rel
            self.assertTrue(f.is_file(), f"Missing receipt file for {mod}: {rel}")
            actual = hashlib.sha256(f.read_bytes()).hexdigest()
            self.assertEqual(actual, src_hashes.get(mod), f"SHA mismatch on {mod}")
        exec_mod = next(
            (m for m in (data.get("modules") or []) if m.get("module") == "DaoliGrammar.FormalChinese.ExecutableContract"),
            None,
        )
        self.assertIsNotNone(exec_mod, "Missing DaoliGrammar.FormalChinese.ExecutableContract in receipt")
        thm_axioms = (exec_mod or {}).get("axiom_dependencies") or {}
        for req in (
            "FormalChineseContract.metaLift_strict_descent_accepted",
            "FormalChineseContract.metaLift_same_level_rejected",
            "FormalChineseContract.metaLift_inverted_level_rejected",
            "FormalChineseContract.verifyTermAt_monotone_strata",
        ):
            self.assertIn(req, thm_axioms, f"Missing Wall-4 metaLift theorem in receipt: {req}")
            self.assertEqual(thm_axioms[req], [], f"Non-zero axioms on {req}")

    def test_rejects_level_discarding_metaLift_tamper(self) -> None:
        exec_path = HERE / "DaoliGrammar" / "FormalChinese" / "ExecutableContract.lean"
        src = exec_path.read_text(encoding="utf-8")
        pattern = re.compile(
            r"  \| \.metaLift lvl body =>\n"
            r"    match outerLevel with\n"
            r"    \| none => verifyTermAt \(some lvl\) body\n"
            r"    \| some outer => decide \(lvl < outer\) && verifyTermAt \(some lvl\) body"
        )
        self.assertIsNotNone(pattern.search(src), "Expected stratum-aware .metaLift arm in ExecutableContract.lean")
        tampered_src = pattern.sub("  | .metaLift _ body => verifyTermAt none body", src, count=1)
        self.assertNotEqual(tampered_src, src)

        core = cdg.core
        index = core.module_index()
        order = cdg.mc.closure(index, "DaoliGrammar.FormalChinese.Syntax")
        sources = {name: index[name][0].read_bytes() for name in order}
        _, lean_bin, _ = core.resolve_lean(HERE, cdg.TOOLCHAIN, cdg.DEFAULT_LEAN)
        lean_bin_sha = core.audit_support.digest(lean_bin.read_bytes())
        keys = core.module_keys([cdg.TOOLCHAIN, lean_bin_sha], sources, order)

        with tempfile.TemporaryDirectory(prefix="dg_metaLift_tamper_") as td:
            work = Path(td)
            env = {**os.environ, "LEAN_PATH": str(work)}
            for mod in order:
                olean = mod.replace(".", "/") + ".olean"
                out_path = work / olean
                out_path.parent.mkdir(parents=True, exist_ok=True)
                found = core.reuse(keys[mod], [out_path], runner=core.RUNNER)
                if found is None:
                    proc = subprocess.run(
                        [str(lean_bin), "-o", str(out_path), str(index[mod][0])],
                        cwd=LEAN_ROOT,
                        env=env,
                        capture_output=True,
                        text=True,
                        timeout=120,
                    )
                    self.assertEqual(proc.returncode, 0, f"Upstream compile failed for {mod}: {proc.stdout}\n{proc.stderr}")
            tampered_file = work / "TamperedExecutableContract.lean"
            tampered_file.write_text(tampered_src, encoding="utf-8")
            proc = subprocess.run(
                [str(lean_bin), str(tampered_file)],
                cwd=LEAN_ROOT,
                env=env,
                capture_output=True,
                text=True,
                timeout=120,
            )
            self.assertNotEqual(
                proc.returncode,
                0,
                "Level-discarding `.metaLift _ body => verifyTermAt none body` tamper unexpectedly passed Lean!",
            )


if __name__ == "__main__":
    unittest.main()
