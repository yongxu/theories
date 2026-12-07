#!/usr/bin/env python3
"""Adversarial tamper suite for unified `DaoliGrammar` (Row LU1, `-B -O`-safe)."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
BECOMING_DIR = LEAN_ROOT / "becoming"
for _p in (HERE, LEAN_ROOT, BECOMING_DIR):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))
import check_becoming as core  # noqa: E402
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

    def test_lean_negative_substrate_tamper(self) -> None:
        olean_root = (
            Path(os.environ["BECOMING_OLEAN_ROOT"])
            if os.environ.get("BECOMING_OLEAN_ROOT")
            else (LEAN_ROOT / ".lake" / "build" / "lib" / "lean")
        )
        if not olean_root.is_dir():
            return
        command, _, _ = core.resolve_lean(HERE, cdg.TOOLCHAIN, cdg.DEFAULT_LEAN)
        env = {**os.environ, "LEAN_PATH": str(olean_root)}
        with tempfile.TemporaryDirectory(prefix="dg-lean-tamper-") as td:
            tdir = Path(td)
            pos = tdir / "Pos.lean"
            pos.write_text(
                "import DaoliGrammar.SemiringFieldFiber\n"
                "example : ¬ CognitiveSubstrate.Idempotent CognitiveSubstrate.gf2Field.toValueBase :=\n"
                "  CognitiveSubstrate.idempotent_base_cannot_be_field CognitiveSubstrate.gf2Field\n",
                encoding="utf-8",
            )
            p_pos = subprocess.run([*command, str(pos)], cwd=str(tdir), env=env, text=True, capture_output=True, timeout=120)
            self.assertEqual(p_pos.returncode, 0, p_pos.stdout + p_pos.stderr)

            neg = tdir / "Neg.lean"
            neg.write_text(
                "import DaoliGrammar.SemiringFieldFiber\n"
                "example : CognitiveSubstrate.Idempotent CognitiveSubstrate.gf2Field.toValueBase :=\n"
                "  CognitiveSubstrate.idempotent_base_cannot_be_field CognitiveSubstrate.gf2Field\n",
                encoding="utf-8",
            )
            p_neg = subprocess.run([*command, str(neg)], cwd=str(tdir), env=env, text=True, capture_output=True, timeout=120)
            self.assertNotEqual(p_neg.returncode, 0)
            low = (p_neg.stdout + p_neg.stderr).lower()
            self.assertNotIn("unknown identifier", low)
            self.assertNotIn("unknown constant", low)

    def test_receipt_sha256_integrity_and_zero_axioms(self) -> None:
        if os.environ.get("BECOMING_SKIP_RECEIPT_TEST") == "1":
            return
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
        mods_by_name = {m["module"]: m for m in data.get("modules") or [] if isinstance(m, dict)}
        exec_mod = mods_by_name["DaoliGrammar.FormalChinese.ExecutableContract"]
        ax_deps = exec_mod.get("axiom_dependencies") or {}
        for req_thm in (
            "FormalChineseContract.metaLift_self_ref_rejected",
            "FormalChineseContract.metaLift_inversion_rejected",
            "FormalChineseContract.metaLift_strict_descent_admitted",
        ):
            self.assertIn(req_thm, ax_deps)
            self.assertEqual(ax_deps[req_thm], [], req_thm)


if __name__ == "__main__":
    unittest.main()
