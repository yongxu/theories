"""Stdlib tests for wen/scripts/render_evidence.py (L5 / L8 single-source pilot)."""

from __future__ import annotations

import ast
from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
SCRIPTS_DIR = REPO_ROOT / "wen" / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import render_evidence as re_mod  # noqa: E402


class TestRenderEvidence(unittest.TestCase):
    def test_ast_zero_bare_asserts_zero_float_literals(self) -> None:
        for path in (SCRIPTS_DIR / "render_evidence.py", Path(__file__)):
            tree = ast.parse(path.read_text(encoding="utf-8"))
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            floats = [
                n.value
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            self.assertEqual(asserts, [], str(path))
            self.assertEqual(floats, [], str(path))

    def test_live_check_passes_for_l5_and_l8(self) -> None:
        res = re_mod.render_and_check()
        self.assertEqual(res["status"], "PASS", res.get("errors"))
        self.assertGreaterEqual(res["selectors_checked"], 7)
        self.assertEqual(len(res["rendered"]), 3)

    def test_negative_drift_detection_fails_cleanly(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            drifted_loop = Path(tmp) / "LOOP.md"
            drifted_loop.write_text("| **L5** | placeholder row missing bridge tokens |\n", encoding="utf-8")
            res = re_mod.render_and_check(loop_path=drifted_loop)
            self.assertEqual(res["status"], "FAIL")
            self.assertTrue(any("L8" in err or "missing bound token" in err for err in res["errors"]))

            empty_selectors = Path(tmp) / "empty.json"
            empty_selectors.write_text('{"entries": []}', encoding="utf-8")
            res_empty = re_mod.render_and_check(selectors_path=empty_selectors)
            self.assertEqual(res_empty["status"], "FAIL")


if __name__ == "__main__":
    unittest.main()
