#!/usr/bin/env python3
"""Negative tamper tests for Paper 10's `verify_citations.py` (`-O`-safe, zero bare `assert`)."""
from __future__ import annotations

from contextlib import redirect_stdout
import importlib.util
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("paper10_verify_citations", HERE / "verify_citations.py")
if spec is None or spec.loader is None:
    raise RuntimeError("Cannot load Paper 10 verifier")
vc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(vc)


class TestVerifyCitations(unittest.TestCase):
    def test_1_comment_stripper_handles_nested_and_line_comments(self) -> None:
        src = "/- outer /- inner -/ outer -/\n-- line /-\ntheorem ok : True := trivial\n"
        cleaned = vc.strip_lean_comments(src)
        self.assertIn("theorem ok", cleaned)
        self.assertNotIn("inner", cleaned)
        self.assertEqual(cleaned.count("\n"), src.count("\n"))
        self.assertEqual(vc.strip_lean_comments("foo/- nested /- comment -/ -/bar").split(), ["foo", "bar"])
        with self.assertRaisesRegex(RuntimeError, "Unclosed block comment"):
            vc.strip_lean_comments("/- outer /- inner -/")

    def test_2_extract_header_ignores_nested_let_assign(self) -> None:
        src = "theorem foo :\n  let x := 1\n  x = 1 := rfl\n"
        sig = vc.extract_complete_header_signature(src, 1)
        self.assertEqual(sig, "theorem foo : let x := 1 x = 1")
        nested = "theorem bar (h : (let y := 2; y = 2)) :\n  let x := (let z := 1; z)\n  let y := x + 1\n  y = 2 := by rfl\n"
        self.assertEqual(
            vc.extract_complete_header_signature(nested, 1),
            "theorem bar (h : (let y := 2; y = 2)) : let x := (let z := 1; z) let y := x + 1 y = 2",
        )

    def test_3_parse_paper_table_catches_duplicate_id(self) -> None:
        dup = (
            "| `C1.1` | `A.b` | `[]` | [f#L1](f#L1) | desc |\n"
            "| `C1.1` | `A.b` | `[]` | [f#L1](f#L1) | desc |\n"
        )
        with self.assertRaises(RuntimeError):
            vc.parse_paper_audit_table(dup)

    def test_4_live_paper_passes_strict_lines(self) -> None:
        output = io.StringIO()
        with redirect_stdout(output):
            rc = vc.main(["--strict-lines"])
        self.assertEqual(rc, 0)
        self.assertEqual(json.loads(output.getvalue())["citations_verified"], 31)
        cits = json.loads((HERE / "citations.json").read_text(encoding="utf-8"))
        self.assertEqual(len(cits["anchors"]), 31)

    def test_5_rejects_nonexistent_file_even_when_citation_and_paper_agree(self) -> None:
        orig_cits_path = vc.CITATIONS_PATH
        orig_paper_path = vc.PAPER_PATH
        try:
            with tempfile.TemporaryDirectory() as td:
                td_p = Path(td)
                fake_cits = json.loads(orig_cits_path.read_text(encoding="utf-8"))
                fake_cits["anchors"][0]["file"] = "cognitive-attractors/GhostNonexistent.lean"
                cits_tmp = td_p / "citations.json"
                cits_tmp.write_text(json.dumps(fake_cits), encoding="utf-8")

                paper_txt = orig_paper_path.read_text(encoding="utf-8").replace(
                    "CognitiveAttractorsCore.lean#L283",
                    "GhostNonexistent.lean#L283",
                )
                paper_tmp = td_p / "paper-zh.md"
                paper_tmp.write_text(paper_txt, encoding="utf-8")

                vc.CITATIONS_PATH = cits_tmp
                vc.PAPER_PATH = paper_tmp
                with self.assertRaisesRegex(RuntimeError, r"Citation file mismatch"):
                    vc.main(["--strict-lines"])
        finally:
            vc.CITATIONS_PATH = orig_cits_path
            vc.PAPER_PATH = orig_paper_path


if __name__ == "__main__":
    unittest.main()
