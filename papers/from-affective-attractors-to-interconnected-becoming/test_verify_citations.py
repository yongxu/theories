#!/usr/bin/env python3
"""-O-safe negative tamper & parser tests for Paper 11 `verify_citations.py` (zero bare `assert`)."""
from __future__ import annotations

from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import verify_citations as vc  # noqa: E402


class TestPaper11VerifyCitations(unittest.TestCase):
    def test_1_live_verification_passes(self) -> None:
        rc = vc.main(["--strict-lines"])
        self.assertEqual(rc, 0)

    def test_2_strip_comments_handles_nested_blocks_and_strings(self) -> None:
        src = '/- outer /- sorry -/ -/\n-- axiom\ndef s := "unsafe"\ntheorem ok : True := trivial\n'
        cleaned = vc.strip_lean_comments(src)
        self.assertEqual(cleaned.count("\n"), src.count("\n"))
        self.assertNotIn("sorry", cleaned)
        self.assertNotIn("axiom", cleaned)
        self.assertNotIn("unsafe", cleaned)
        self.assertIn("theorem ok", cleaned)

    def test_3_extract_header_skips_nested_let_assign(self) -> None:
        src = "theorem demo (x : Nat) :\n    let y := x + 1\n    y = x + 1 := by\n  rfl\n"
        sig = vc.extract_complete_header_signature(src, 1)
        self.assertEqual(sig, "theorem demo (x : Nat) : let y := x + 1 y = x + 1")

    def test_4_parse_audit_table_rejects_duplicate_and_malformed_rows(self) -> None:
        dup = (
            "## 8. 机器可核查总账（Audit Table）\n"
            "| `S1.1` | `EA1` | `A.t` | `[]` | [f.lean#L1](f.lean#L1) | note |\n"
            "| `S1.1` | `EA1` | `A.t` | `[]` | [f.lean#L1](f.lean#L1) | note |\n"
        )
        with self.assertRaisesRegex(RuntimeError, r"Duplicate ID S1\.1"):
            vc.parse_paper_audit_table(dup)

        bad = (
            "## 8. 机器可核查总账（Audit Table）\n"
            "| `S1.1` | `EA9` | `A.t` | `[]` | [f.lean#L1](f.lean#L1) | note |\n"
        )
        with self.assertRaisesRegex(RuntimeError, r"Malformed citation row"):
            vc.parse_paper_audit_table(bad)

    def test_5_verify_markdown_links_rejects_broken_and_wrong_lean_anchor(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_p11_link_") as td:
            td_path = Path(td)
            lean_file = td_path / "Sample.lean"
            lean_file.write_text("-- comment\ntheorem real_thm : True := trivial\n", encoding="utf-8")
            md = td_path / "doc.md"

            md.write_text("[broken](nope.md)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Broken relative link"):
                vc.verify_markdown_links(md)

            md.write_text("[bad line](Sample.lean#L1)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"does not land on a declaration"):
                vc.verify_markdown_links(md)

            md.write_text("[good](Sample.lean#L2)\n", encoding="utf-8")
            self.assertEqual(vc.verify_markdown_links(md), 1)

    def test_6_rejects_unclosed_block_comment(self) -> None:
        with self.assertRaisesRegex(RuntimeError, r"Unclosed block comment"):
            vc.strip_lean_comments("/- unclosed\ntheorem ok : True := trivial\n")


if __name__ == "__main__":
    unittest.main()
