#!/usr/bin/env python3
"""Unit and tamper tests for the L5 Real-Harm FiniteLog Split Bridge verifier."""

from __future__ import annotations

import ast
import tempfile
import unittest
from pathlib import Path

import verify_l5_real_harm as v

HERE = Path(__file__).resolve().parent
LEAN_BRIDGE = HERE.parents[2] / "formal" / "Dao" / "Alignment" / "RealHarmSplitBridge.lean"


class TestL5RealHarmVerifier(unittest.TestCase):
    def test_check_cli_passes(self) -> None:
        self.assertEqual(v.main(["--check"]), 0)

    def test_script_hygiene_zero_float_zero_assert(self) -> None:
        for path in (HERE / "verify_l5_real_harm.py", HERE / "test_l5_real_harm.py"):
            src = path.read_text(encoding="utf-8")
            self.assertNotIn("/Users" + "/", src)
            tree = ast.parse(src, filename=str(path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"Bare assert found in {path.name}")
                if isinstance(node, ast.Constant):
                    self.assertNotIsInstance(node.value, float, f"Float literal found in {path.name}")

    def test_tampered_lean_row_fails_closed(self) -> None:
        orig = LEAN_BRIDGE.read_text(encoding="utf-8")
        needle = "⟨45, true, false, false, true⟩"
        self.assertIn(needle, orig)
        tampered = orig.replace(needle, "⟨45, true, false, false, false⟩", 1)
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_lean = Path(tmpdir) / "RealHarmSplitBridge.lean"
            tmp_lean.write_text(tampered, encoding="utf-8")
            with self.assertRaises(RuntimeError):
                v.build_report(lean_path=tmp_lean)


if __name__ == "__main__":
    unittest.main()
