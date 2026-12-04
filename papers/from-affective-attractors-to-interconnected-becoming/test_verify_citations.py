#!/usr/bin/env python3
"""-O-safe negative tamper & parser tests for Paper 14 `verify_citations.py` (zero bare `assert`)."""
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
        cleaned = vc.strip_lean_comments(src, strip_strings=True)
        self.assertEqual(cleaned.count("\n"), src.count("\n"))
        self.assertNotIn("sorry", cleaned)
        self.assertNotIn("axiom", cleaned)
        self.assertNotIn("unsafe", cleaned)
        self.assertIn("theorem ok", cleaned)

    def test_3_extract_header_skips_nested_let_and_preserves_strings(self) -> None:
        src = "theorem demo (x : Nat) :\n    let y := x + 1\n    y = x + 1 := by\n  rfl\n"
        sig = vc.extract_complete_header_signature(src, 1)
        self.assertEqual(sig, "theorem demo (x : Nat) : let y := x + 1 y = x + 1")

        s1 = 'theorem ex : "a b" = "a b" := rfl\n'
        s2 = 'theorem ex : "a  b" = "a  b" := rfl\n'
        s3 = 'theorem ex : "a\nb" = "a\nb" := rfl\n'
        s4 = 'theorem ex : "a\n\ntheorem inner\nb" = "a\n\ntheorem inner\nb" := rfl\n'
        s5 = 'theorem ex : "a\u2028b" = "a\u2028b" := rfl\n'
        s6 = 'theorem ex : "a\u0085b" = "a\u0085b" := rfl\n'
        sig1 = vc.extract_complete_header_signature(s1, 1)
        sig2 = vc.extract_complete_header_signature(s2, 1)
        sig3 = vc.extract_complete_header_signature(s3, 1)
        sig4 = vc.extract_complete_header_signature(s4, 1)
        sig5 = vc.extract_complete_header_signature(s5, 1)
        sig6 = vc.extract_complete_header_signature(s6, 1)
        self.assertNotEqual(sig1, sig2)
        self.assertNotEqual(sig1, sig3)
        self.assertNotEqual(sig3, sig5)
        self.assertNotEqual(sig3, sig6)
        self.assertIn('"a b"', sig1)
        self.assertIn('"a  b"', sig2)
        self.assertIn('"a\nb"', sig3)
        self.assertIn('"a\n\ntheorem inner\nb"', sig4)
        self.assertIn('"a\u2028b"', sig5)
        self.assertIn('"a\u0085b"', sig6)

    def test_4_parse_audit_table_rejects_duplicate_malformed_and_empty_summary(self) -> None:
        hdr = (
            "## 8. 机器可核查总账（Audit Table）\n"
            "| 编号 | 包 | 完整定理名 | 公理 | 源码锚点 | 精确前提与已证核心结论 |\n"
            "|---|---|---|---|---|---|\n"
        )
        dup = (
            hdr
            + "| `S1.1` | `EA1` | `A.t` | `[]` | [f.lean#L1](f.lean#L1) | note |\n"
            + "| `S1.1` | `EA1` | `A.t` | `[]` | [f.lean#L1](f.lean#L1) | note |\n"
        )
        with self.assertRaisesRegex(RuntimeError, r"Duplicate ID S1\.1"):
            vc.parse_paper_audit_table(dup)

        bad = hdr + "| `S1.1` | `EA9` | `A.t` | `[]` | [f.lean#L1](f.lean#L1) | note |\n"
        with self.assertRaisesRegex(RuntimeError, r"Malformed citation row"):
            vc.parse_paper_audit_table(bad)

        empty_summary = hdr + "| `S1.1` | `EA1` | `A.t` | `[]` | [f.lean#L1](f.lean#L1) |   |\n"
        with self.assertRaisesRegex(RuntimeError, r"Empty summary cell"):
            vc.parse_paper_audit_table(empty_summary)

        # Missing GFM delimiter row, 4-space indented table, and HTML-commented table MUST ALL fail!
        no_delim = (
            "## 8. 机器可核查总账（Audit Table）\n"
            "| 编号 | 包 | 完整定理名 | 公理 | 源码锚点 | 精确前提与已证核心结论 |\n"
            "| `S1.1` | `EA1` | `A.t` | `[]` | [f.lean#L1](f.lean#L1) | note |\n"
        )
        with self.assertRaisesRegex(RuntimeError, r"Missing rendered GFM table"):
            vc.parse_paper_audit_table(no_delim)

        indented_table = (
            "## 8. 机器可核查总账（Audit Table）\n\n"
            "    | 编号 | 包 | 完整定理名 | 公理 | 源码锚点 | 精确前提与已证核心结论 |\n"
            "    |---|---|---|---|---|---|\n"
            "    | `S1.1` | `EA1` | `A.t` | `[]` | [f.lean#L1](f.lean#L1) | note |\n"
        )
        with self.assertRaisesRegex(RuntimeError, r"Disallowed indented code block"):
            vc.parse_paper_audit_table(indented_table)

        commented_table = (
            "## 8. 机器可核查总账（Audit Table）\n"
            "<!--\n"
            "| 编号 | 包 | 完整定理名 | 公理 | 源码锚点 | 精确前提与已证核心结论 |\n"
            "|---|---|---|---|---|---|\n"
            "| `S1.1` | `EA1` | `A.t` | `[]` | [f.lean#L1](f.lean#L1) | note |\n"
            "-->\n"
        )
        with self.assertRaisesRegex(RuntimeError, r"Disallowed raw HTML / HTML comment block"):
            vc.parse_paper_audit_table(commented_table)

        no_src_link = hdr + "| `S1.1` | `EA1` | `A.t` | `[]` | f.lean#L1 | note |\n"
        with self.assertRaisesRegex(RuntimeError, r"Expected exactly 1 rendered hyperlink in §8 row S1\.1 source cell"):
            vc.parse_paper_audit_table(no_src_link)

        # Wrapping §8 table in `<div>`, putting `\\|` or unescaped `|` inside backticks in the
        # header, moving table under `# Appendix`, or hiding `Audit Table` in `<!-- -->` MUST fail!
        div_wrapped = (
            "## 8. 机器可核查总账（Audit Table）\n"
            "<div>\n"
            "| 编号 | 包 | 完整定理名 | 公理 | 源码锚点 | 精确前提与已证核心结论 |\n"
            "|---|---|---|---|---|---|\n"
            "| `S1.1` | `EA1` | `A.t` | `[]` | [f.lean#L1](f.lean#L1) | note |\n"
            "</div>\n"
        )
        with self.assertRaisesRegex(RuntimeError, r"Disallowed raw HTML / HTML comment block"):
            vc.parse_paper_audit_table(div_wrapped)

        pipe_in_code_hdr = (
            "## 8. 机器可核查总账（Audit Table）\n"
            "| 编号 | 包 | `完整|定理名` | 公理 | 源码锚点 | 精确前提与已证核心结论 |\n"
            "|---|---|---|---|---|---|\n"
            "| `S1.1` | `EA1` | `A.t` | `[]` | [f.lean#L1](f.lean#L1) | note |\n"
        )
        with self.assertRaisesRegex(RuntimeError, r"Missing rendered GFM table"):
            vc.parse_paper_audit_table(pipe_in_code_hdr)

        double_bs_pipe_hdr = (
            "## 8. 机器可核查总账（Audit Table）\n"
            "| 编号\\\\| 包 | 完整定理名 | 公理 | 源码锚点 | 精确前提与已证核心结论 |\n"
            "|---|---|---|---|---|---|\n"
            "| `S1.1` | `EA1` | `A.t` | `[]` | [f.lean#L1](f.lean#L1) | note |\n"
        )
        with self.assertRaisesRegex(RuntimeError, r"Missing rendered GFM table|Disallowed Markdown backslash escape"):
            vc.parse_paper_audit_table(double_bs_pipe_hdr)

        h1_resets_sec8 = (
            "## 8. 机器可核查总账（Audit Table）\n\n"
            "# Appendix\n\n"
            "| 编号 | 包 | 完整定理名 | 公理 | 源码锚点 | 精确前提与已证核心结论 |\n"
            "|---|---|---|---|---|---|\n"
            "| `S1.1` | `EA1` | `A.t` | `[]` | [f.lean#L1](f.lean#L1) | note |\n"
        )
        with self.assertRaisesRegex(RuntimeError, r"Missing rendered GFM table in section 8 Audit Table"):
            vc.parse_paper_audit_table(h1_resets_sec8)

        commented_heading = (
            "## 8. <!-- Audit Table -->\n"
            "| 编号 | 包 | 完整定理名 | 公理 | 源码锚点 | 精确前提与已证核心结论 |\n"
            "|---|---|---|---|---|---|\n"
            "| `S1.1` | `EA1` | `A.t` | `[]` | [f.lean#L1](f.lean#L1) | note |\n"
        )
        with self.assertRaisesRegex(RuntimeError, r"Disallowed raw HTML/comment"):
            vc.parse_paper_audit_table(commented_heading)
        with self.assertRaisesRegex(RuntimeError, r"Missing visible paper section 8 Audit Table"):
            vc.parse_paper_audit_table(commented_heading, strict_canonical=False)

        # Strict canonical gate rejects reference definitions in controlled docs; non-canonical
        # mode still resolves document-wide references cleanly.
        ref_before_sec8 = (
            "[r-s11]: f.lean#L1\n\n"
            + hdr
            + "| `S1.1` | `EA1` | `A.t` | `[]` | [f.lean#L1][r-s11] | note |\n"
        )
        with self.assertRaisesRegex(RuntimeError, r"Disallowed reference-link definitions"):
            vc.parse_paper_audit_table(ref_before_sec8)
        parsed = vc.parse_paper_audit_table(ref_before_sec8, strict_canonical=False)
        self.assertEqual(parsed["S1.1"]["link_href"], "f.lean#L1")

        # Moving §8 source links inside an HTML `title` attribute, escaping `\<a ...>`, terminating
        # the table with a list item (`- Notes | Sources`), or removing `## 8.` MUST ALL fail!
        span_title_src = hdr + '| `S1.1` | `EA1` | `A.t` | `[]` | <span title="[f.lean#L1](f.lean#L1)"></span> | note |\n'
        with self.assertRaisesRegex(RuntimeError, r"Disallowed raw HTML"):
            vc.parse_paper_audit_table(span_title_src)
        with self.assertRaisesRegex(RuntimeError, r"Expected exactly 1 rendered hyperlink in §8 row S1\.1 source cell"):
            vc.parse_paper_audit_table(span_title_src, strict_canonical=False)

        escaped_html_src = hdr + r'| `S1.1` | `EA1` | `A.t` | `[]` | \<a href="f.lean#L1">f.lean#L1</a> | note |' + "\n"
        with self.assertRaisesRegex(RuntimeError, r"Disallowed Markdown backslash escape"):
            vc.parse_paper_audit_table(escaped_html_src)

        list_ends_table = (
            hdr
            + "- Notes | Sources\n"
            + "| `S1.1` | `EA1` | `A.t` | `[]` | [f.lean#L1](f.lean#L1) | note |\n"
        )
        with self.assertRaisesRegex(RuntimeError, r"Disallowed lazy continuation line"):
            vc.parse_paper_audit_table(list_ends_table, strict_canonical=True)
        self.assertEqual(vc.parse_paper_audit_table(list_ends_table, strict_canonical=False), {})

        no_h2_heading = (
            "### 8. 机器可核查总账（Audit Table）\n"
            "| 编号 | 包 | 完整定理名 | 公理 | 源码锚点 | 精确前提与已证核心结论 |\n"
            "|---|---|---|---|---|---|\n"
            "| `S1.1` | `EA1` | `A.t` | `[]` | [f.lean#L1](f.lean#L1) | note |\n"
        )
        with self.assertRaisesRegex(RuntimeError, r"Missing visible paper section 8 Audit Table"):
            vc.parse_paper_audit_table(no_h2_heading)

        # Round 11 regressions: `<dest>"proof"` without space, NBSP in delimiter cell, link tooltip
        # in `## 8.` heading, and single escaped pipe `\|` in header MUST ALL fail!
        no_ws_title_src = hdr + '| `S1.1` | `EA1` | `A.t` | `[]` | [f.lean#L1](<f.lean#L1>"proof") | note |\n'
        with self.assertRaisesRegex(RuntimeError, r"Disallowed link title"):
            vc.parse_paper_audit_table(no_ws_title_src)
        with self.assertRaisesRegex(RuntimeError, r"Expected exactly 1 rendered hyperlink in §8 row S1\.1 source cell"):
            vc.parse_paper_audit_table(no_ws_title_src, strict_canonical=False)

        nbsp_delim = (
            "## 8. 机器可核查总账（Audit Table）\n"
            "| 编号 | 包 | 完整定理名 | 公理 | 源码锚点 | 精确前提与已证核心结论 |\n"
            "|\u00a0---\u00a0|---|---|---|---|---|\n"
            "| `S1.1` | `EA1` | `A.t` | `[]` | [f.lean#L1](f.lean#L1) | note |\n"
        )
        with self.assertRaisesRegex(RuntimeError, r"Disallowed Unicode whitespace|Missing rendered GFM table"):
            vc.parse_paper_audit_table(nbsp_delim)
        with self.assertRaisesRegex(RuntimeError, r"Missing rendered GFM table"):
            vc.parse_paper_audit_table(nbsp_delim, strict_canonical=False)

        tooltip_heading = (
            '## 8. [Notes](README.md "Audit Table")\n'
            "| 编号 | 包 | 完整定理名 | 公理 | 源码锚点 | 精确前提与已证核心结论 |\n"
            "|---|---|---|---|---|---|\n"
            "| `S1.1` | `EA1` | `A.t` | `[]` | [f.lean#L1](f.lean#L1) | note |\n"
        )
        with self.assertRaisesRegex(RuntimeError, r"Disallowed link title"):
            vc.parse_paper_audit_table(tooltip_heading)
        with self.assertRaisesRegex(RuntimeError, r"Missing visible paper section 8 Audit Table"):
            vc.parse_paper_audit_table(tooltip_heading, strict_canonical=False)

        escaped_pipe_hdr = (
            "## 8. 机器可核查总账（Audit Table）\n"
            r"| 编号 \| 标题 | 包 | 完整定理名 | 公理 | 源码锚点 | 精确前提与已证核心结论 |" + "\n"
            "|---|---|---|---|---|---|\n"
            "| `S1.1` | `EA1` | `A.t` | `[]` | [f.lean#L1](f.lean#L1) | note |\n"
        )
        with self.assertRaisesRegex(RuntimeError, r"Disallowed Markdown backslash escape"):
            vc.parse_paper_audit_table(escaped_pipe_hdr)

        # Unmatched backtick in cell 4 + matching backtick in cell 5 must NOT hide escaped/raw HTML across cells!
        cross_cell_code = (
            "## 8. 机器可核查总账（Audit Table）\n"
            "| 编号 | 包 | 完整定理名 | 公理 | 源码锚点 | 精确前提与已证核心结论 |\n"
            "|---|---|---|---|---|---|\n"
            r'| `S1.1` | `EA1` | `A.t` | `[]` | `\<a href="f.lean#L1">f.lean#L1</a> | `note |' + "\n"
        )
        with self.assertRaisesRegex(RuntimeError, r"Disallowed Markdown backslash escape"):
            vc.parse_paper_audit_table(cross_cell_code)

        cross_cell_html = (
            "## 8. 机器可核查总账（Audit Table）\n"
            "| 编号 | 包 | 完整定理名 | 公理 | 源码锚点 | 精确前提与已证核心结论 |\n"
            "|---|---|---|---|---|---|\n"
            '| `S1.1` | `EA1` | `A.t` | `[]` | `<a href="f.lean#L1">f.lean#L1</a> | `note |\n'
        )
        with self.assertRaisesRegex(RuntimeError, r"Disallowed raw HTML"):
            vc.parse_paper_audit_table(cross_cell_html)

        # Arabic-Indic digits (`#L١٢٣`) and leading-zero (`#L01`) line anchors in §8 must be rejected!
        arabic_frag_table = (
            "## 8. 机器可核查总账（Audit Table）\n"
            "| 编号 | 包 | 完整定理名 | 公理 | 源码锚点 | 精确前提与已证核心结论 |\n"
            "|---|---|---|---|---|---|\n"
            "| `S1.1` | `EA1` | `A.t` | `[]` | [f.lean#L123](f.lean#L\u0661\u0662\u0663) | note |\n"
        )
        with self.assertRaisesRegex(RuntimeError, r"Malformed #L<line> anchor"):
            vc.parse_paper_audit_table(arabic_frag_table)

        leading_zero_table = (
            "## 8. 机器可核查总账（Audit Table）\n"
            "| 编号 | 包 | 完整定理名 | 公理 | 源码锚点 | 精确前提与已证核心结论 |\n"
            "|---|---|---|---|---|---|\n"
            "| `S1.1` | `EA1` | `A.t` | `[]` | [f.lean#L1](f.lean#L01) | note |\n"
        )
        with self.assertRaisesRegex(RuntimeError, r"Malformed #L<line> anchor"):
            vc.parse_paper_audit_table(leading_zero_table)

    def test_5_verify_markdown_links_rejects_broken_wrong_decl_malformed_frag_and_empty(self) -> None:
        with tempfile.TemporaryDirectory(prefix="_p11_link_") as td:
            td_path = Path(td)
            lean_file = td_path / "Sample.lean"
            lean_file.write_text(
                "-- comment\n"
                "theorem real_thm : True := trivial\n"
                "theorem other_thm : True := trivial\n",
                encoding="utf-8",
            )
            md = td_path / "doc.md"

            md.write_text("   \n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Empty markdown document"):
                vc.verify_markdown_links(md)

            md.write_text("[broken](nope.md)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Broken relative link"):
                vc.verify_markdown_links(md)

            md.write_text("[`real_thm`](Sample.lean#L1)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"does not land on a declaration"):
                vc.verify_markdown_links(md)

            # Valid declaration line, but wrong theorem name!
            md.write_text("[`real_thm`](Sample.lean#L3)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"lands on 'other_thm', expected 'real_thm'"):
                vc.verify_markdown_links(md)

            # Malformed Lean fragment `#L2x` must be rejected!
            md.write_text("[`real_thm`](Sample.lean#L2x)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Malformed Lean line fragment"):
                vc.verify_markdown_links(md)

            # Citation ID bound to wrong line must be rejected!
            by_id = {"S1.1": {"file": "Sample.lean", "line": 2}}
            md.write_text("[`S1.1`](Sample.lean#L3)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"points to wrong line L3 != L2"):
                vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path)

            # Stripping `#L...` from a declaration link must fail EVEN when enough other valid anchors remain!
            md.write_text(
                "[`real_thm`](Sample.lean) · [`real_thm`](Sample.lean#L2) · [`other_thm`](Sample.lean#L3)\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, r"Missing #L<line> anchor on Lean link"):
                vc.verify_markdown_links(md, min_lean_links=1)

            # Intentional file-level link (filename label) without `#L...` is allowed beside valid anchors,
            # while still not counting toward `min_lean_links`.
            md.write_text("[Sample.lean](Sample.lean)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Too few validated Lean declaration links"):
                vc.verify_markdown_links(md, min_lean_links=1)
            md.write_text("[Sample.lean](Sample.lean) · [`real_thm`](Sample.lean#L2)\n", encoding="utf-8")
            self.assertEqual(vc.verify_markdown_links(md, min_lean_links=1), 2)

            # Wrapping Lean citations in inline code spans, HTML comments, images, indented code,
            # or blockquote-fenced code must ALL fail!
            md.write_text("``[`real_thm`](Sample.lean#L2)`` · `[other_thm](Sample.lean#L3)`\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Too few validated Lean declaration links"):
                vc.verify_markdown_links(md, min_lean_links=1)

            md.write_text("<!-- [`real_thm`](Sample.lean#L2) -->\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Disallowed raw HTML / HTML comment block"):
                vc.verify_markdown_links(md, min_lean_links=1)

            md.write_text("![`real_thm`](Sample.lean#L2)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Disallowed Markdown image syntax"):
                vc.verify_markdown_links(md, min_lean_links=1)

            md.write_text("![`real_thm`][real_thm]\n\n[real_thm]: Sample.lean#L2\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Disallowed reference-link definitions"):
                vc.verify_markdown_links(md, min_lean_links=1)

            md.write_text("    [`real_thm`](Sample.lean#L2)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Disallowed indented code block"):
                vc.verify_markdown_links(md, min_lean_links=1)

            md.write_text("> ```\n> [`real_thm`](Sample.lean#L2)\n> ```\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Too few validated Lean declaration links"):
                vc.verify_markdown_links(md, min_lean_links=1)

            # All raw HTML smuggling, entity smuggling, backslash-escape smuggling, reference-def
            # smuggling, empty destinations, and partial emphasis MUST fail!
            other_md = td_path / "other.md"
            other_md.write_text('# Target Heading\nline 2\n<a name="ok-a"></a>\n<span name="unused"></span>\n', encoding="utf-8")

            for bad_md in (
                '<a data-href="Sample.lean#L2" href="other.md">S1.1</a>\n',
                '<a href="Sample.lean&amp;#35;L2">S1.1</a>\n',
                '<a title="<!--" href="other.md">S1.1</a>\n',
                '<textarea>Note</textarea> <a href="other.md">S1.1</a>\n',
                '[S1.<span title=">">1</span>](other.md)\n',
                "[S1.1]()\n",
                '<a href="">S1.1</a>\n',
                "[S1.1][bqref]\n\n> [bqref]: other.md\n",
                r"\`[S1.1](other.md)\`" + "\n",
                r"\\[S1.1](other.md)" + "\n",
                '[S1.1][mlref]\n\n[mlref]: other.md "line 1\n# [S1.1](other.md)\nline 3"\n',
                '<!-- note --> <a href="other.md">S1.1</a>\n',
                "[S1.**1**](other.md)\n",
                "[S1&#46;1](other.md)\n",
            ):
                md.write_text(bad_md, encoding="utf-8")
                with self.assertRaises(RuntimeError, msg=f"Should have failed: {bad_md!r}"):
                    vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path)

            # Cross-file HTML anchors on external target files recognize `a[name]` but reject `span[name]`!
            md.write_text("[bad](other.md#unused)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Broken markdown anchor other\.md#unused"):
                vc.verify_markdown_links(md)

            md.write_text("[ok](other.md#ok-a)\n", encoding="utf-8")
            self.assertEqual(vc.verify_markdown_links(md), 1)

            # `noncomputable def` and namespace-qualified names must be indexed & enforced!
            ns_lean = td_path / "NsDemo.lean"
            ns_lean.write_text(
                "namespace Alpha\nnoncomputable def helper : Nat := 1\nend Alpha\n"
                "namespace Beta\ndef helper : Nat := 2\nend Beta\n",
                encoding="utf-8",
            )
            ns_decls = vc._parse_lean_file_decls(ns_lean.read_text(encoding="utf-8"))
            self.assertEqual(ns_decls[2], ("helper", "Alpha.helper"))
            self.assertEqual(ns_decls[5], ("helper", "Beta.helper"))
            ns_index = {
                "helper": {(ns_lean.resolve(), 2), (ns_lean.resolve(), 5)},
                "Alpha.helper": {(ns_lean.resolve(), 2)},
                "Beta.helper": {(ns_lean.resolve(), 5)},
            }
            md.write_text("[`Alpha.helper`](NsDemo.lean#L2)\n", encoding="utf-8")
            self.assertEqual(vc.verify_markdown_links(md, decl_index=ns_index, min_lean_links=1), 1)
            md.write_text("[`Alpha.helper`](NsDemo.lean#L5)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"lands on 'Beta\.helper', expected 'Alpha\.helper'"):
                vc.verify_markdown_links(md, decl_index=ns_index, min_lean_links=1)

            # Literal `<!--` inside inline code must NOT hide subsequent headings!
            md.write_text("Use `<!--` literally.\n\n## Real heading\n[ok](#real-heading)\n", encoding="utf-8")
            self.assertEqual(vc.verify_markdown_links(md), 1)

            # Reference-style links are rejected under strict_canonical=True, and still caught by
            # canonical citation binding under strict_canonical=False!
            md.write_text("[`S1.1`][badref]\n\n[badref]: other.md\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Disallowed reference-link definitions"):
                vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path)
            with self.assertRaisesRegex(RuntimeError, r"Citation ID link .* must target its pinned \.lean#L<line>"):
                vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path, strict_canonical=False)

            md.write_text("[`S1.1`](https://example.com)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Citation ID link .* must target its pinned \.lean#L<line>"):
                vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path)

            # Known definitions (via `decl_index`) and pinned theorems must reject same-page `#heading`,
            # external URLs, and non-Lean files!
            decl_index = {"real_thm": {(lean_file.resolve(), 2)}, "LivingDance": {(lean_file.resolve(), 3)}}
            md.write_text("# Heading\n[`real_thm`](#heading)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Lean declaration link .* must target its canonical \.lean#L<line>"):
                vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path, decl_index=decl_index)

            md.write_text("[`LivingDance`](other.md)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Lean declaration link .* must target its canonical \.lean#L<line>"):
                vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path, decl_index=decl_index)

            # Strict canonical mode rejects link titles, backtick-in-title smuggling, email
            # autolinks, and 4-space-indented `---` pseudo-front-matter; non-canonical mode still
            # parses valid titles while catching every smuggling attempt!
            md.write_text('[`real_thm`](Sample.lean#L2 "Real Theorem")\n', encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Disallowed link title"):
                vc.verify_markdown_links(md, min_lean_links=1)
            self.assertEqual(vc.verify_markdown_links(md, min_lean_links=1, strict_canonical=False), 1)
            md.write_text('[`real_thm`](Sample.lean#L3 "Wrong Target")\n', encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"lands on 'other_thm', expected 'real_thm'"):
                vc.verify_markdown_links(md, min_lean_links=1, strict_canonical=False)

            md.write_text('[note](other.md "`") [S1.1](other.md) `\n', encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Disallowed link title"):
                vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path)
            with self.assertRaisesRegex(RuntimeError, r"Citation ID link .* must target its pinned \.lean#L<line>"):
                vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path, strict_canonical=False)

            md.write_text("    ---\n\n[S1.1](other.md)\n\n    ---\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Disallowed indented code block"):
                vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path)
            with self.assertRaisesRegex(RuntimeError, r"Citation ID link .* must target its pinned \.lean#L<line>"):
                vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path, strict_canonical=False)

            md.write_text("Contact <editor@example.org>\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Disallowed autolink"):
                vc.verify_markdown_links(md)

            # Absolute local paths, `file://` URIs, Arabic-Indic digits (`#L٢`), leading-zero `#L02`,
            # column-0 YAML front matter, U+00A0 or `\*` inside external link destinations, and
            # Setext headings with leading U+00A0 must ALL fail in strict canonical mode!
            abs_target = lean_file.resolve().as_posix()
            md.write_text(f"[`real_thm`]({abs_target}#L2)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Absolute or root-relative path disallowed"):
                vc.verify_markdown_links(md, min_lean_links=1)

            md.write_text(f"[`real_thm`](file://{abs_target}#L2)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"URI scheme or colon disallowed"):
                vc.verify_markdown_links(md, min_lean_links=1)

            md.write_text("[`real_thm`](Sample.lean#L\u0662)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Malformed Lean line fragment"):
                vc.verify_markdown_links(md, min_lean_links=1)

            md.write_text("[`real_thm`](Sample.lean#L02)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Malformed Lean line fragment"):
                vc.verify_markdown_links(md, min_lean_links=1)

            md.write_text("---\ntitle: Paper 14\n---\n# Real\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Disallowed YAML/TOML front matter"):
                vc.verify_markdown_links(md)

            md.write_text("[ext](https://example.com/\u00a0)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Disallowed link title, whitespace, escape"):
                vc.verify_markdown_links(md)

            md.write_text(r"[ext](https://example.com/\*)" + "\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Disallowed link title, whitespace, escape"):
                vc.verify_markdown_links(md)

            md.write_text("\u00a0Heading\n=====\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Disallowed Unicode whitespace"):
                vc.verify_markdown_links(md)

            # Leaving repo_root via `..` and re-entering by directory name, internal `..` after a
            # named directory segment, case-mismatched paths, `.git` links, and malformed
            # `.lean#...` / `.lean` / citation-ID labels must ALL fail!
            sub_dir = td_path / "sub"
            sub_dir.mkdir()
            sub_md = sub_dir / "nested.md"
            sub_md.write_text(f"[reenter](../../{td_path.name}/Sample.lean#L2)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"escapes repository root during traversal"):
                vc.verify_markdown_links(sub_md, repo_root=td_path)

            md.write_text("[internal](sub/../Sample.lean#L2)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Non-canonical '\.\.' after directory segment"):
                vc.verify_markdown_links(md, repo_root=td_path)

            md.write_text("[dotseg](Sample.lean/.#L2)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Dot path segment '\.' disallowed"):
                vc.verify_markdown_links(md, repo_root=td_path)

            md.write_text("[trailing-slash](Sample.lean/#L2)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"trailing '/' on non-directory"):
                vc.verify_markdown_links(md, repo_root=td_path)

            md.write_text("[wrongcase](SaMpLe.LeAn#L2)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"missing or wrong-case segment"):
                vc.verify_markdown_links(md, repo_root=td_path)

            (td_path / ".git").write_text("gitdir: /tmp/fake\n", encoding="utf-8")
            md.write_text("[gitmeta](.git)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Link to \.git metadata disallowed"):
                vc.verify_markdown_links(md, repo_root=td_path)
            (td_path / ".git").unlink()

            for bad_label_md, pat in (
                ("[Sample.lean#L02](other.md)\n", r"Malformed Lean file-line label"),
                ("[Sample.lean#L\n02](other.md)\n", r"Malformed Lean file-line label"),
                ("[Sample.lean\n#L2](other.md)\n", r"Malformed Lean file-line label"),
                ("[Sample.lean#L\u0662](other.md)\n", r"Malformed Lean file-line label"),
                ("[Sample.lean#foo](other.md)\n", r"Malformed Lean file-line label"),
                ("[Sample.lean](other.md)\n", r"must target 'Sample\.lean'"),
                ("[S01.1](other.md)\n", r"Malformed citation ID label"),
                ("[S1.\n1](other.md)\n", r"Malformed citation ID label"),
                ("[S\u0661.\u0661](other.md)\n", r"Malformed citation ID label"),
                ("[s1.1](other.md)\n", r"Malformed citation ID label"),
            ):
                md.write_text(bad_label_md, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, pat):
                    vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path, repo_root=td_path)

            # Unindented line after fenced code block inside list item MUST end the list item
            # (not be absorbed into the fence!), and lazy paragraph continuation across blockquote
            # lines MUST NOT split a broken citation link!
            md.write_text("- ~~~\n[S1.1](other.md)\n  ~~~\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Unclosed fenced code block"):
                vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path, repo_root=td_path)
            with self.assertRaisesRegex(RuntimeError, r"Citation ID link .* must target its pinned \.lean#L<line>"):
                vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path, repo_root=td_path, strict_canonical=False)

            md.write_text("> [S1.1\n](other.md)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Disallowed lazy continuation line"):
                vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path, repo_root=td_path)
            with self.assertRaisesRegex(RuntimeError, r"(?s)Citation ID link .* must target its pinned \.lean#L<line>"):
                vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path, repo_root=td_path, strict_canonical=False)

            # Unprefixed `===` lazy line inside blockquote or list item must fail under BOTH
            # strict_canonical=True (disallowed lazy continuation) and strict_canonical=False
            # (kept as literal paragraph text, never a Setext heading, so broken/mismatched links are caught!).
            for lazy_eq_md, pat_noncanon in (
                ("> [proof\n===\nhere](missing-proof.md)\n", r"Broken relative link"),
                ("- [proof\n===\nhere](missing-proof.md)\n", r"Broken relative link"),
                ("> `\n===\n` [S1.1](other.md) `\n", r"Citation ID link .* must target its pinned \.lean#L<line>"),
                ("- `\n===\n` [S1.1](other.md) `\n", r"Citation ID link .* must target its pinned \.lean#L<line>"),
            ):
                md.write_text(lazy_eq_md, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, r"Disallowed lazy continuation line"):
                    vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path, repo_root=td_path)
                with self.assertRaisesRegex(RuntimeError, pat_noncanon):
                    vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path, repo_root=td_path, strict_canonical=False)

            # Quoted/list §8 table with unquoted/unindented delimiter MUST fail under BOTH
            # strict_canonical=True and strict_canonical=False (zero rendered GFM table rows!).
            for bad_lazy_tbl in (
                (
                    "## 8. 机器可核查总账（Audit Table）\n"
                    "> | 编号 | 包 | 完整定理名 | 公理 | 源码锚点 | 精确前提与已证核心结论 |\n"
                    "|---|---|---|---|---|---|\n"
                    "> | `S1.1` | `EA1` | `A.t` | `[]` | [f.lean#L1](f.lean#L1) | note |\n"
                ),
                (
                    "## 8. 机器可核查总账（Audit Table）\n"
                    "- | 编号 | 包 | 完整定理名 | 公理 | 源码锚点 | 精确前提与已证核心结论 |\n"
                    "|---|---|---|---|---|---|\n"
                    "  | `S1.1` | `EA1` | `A.t` | `[]` | [f.lean#L1](f.lean#L1) | note |\n"
                ),
            ):
                with self.assertRaisesRegex(RuntimeError, r"Disallowed lazy continuation line"):
                    vc.parse_paper_audit_table(bad_lazy_tbl, strict_canonical=True)
                with self.assertRaisesRegex(RuntimeError, r"Missing rendered GFM table"):
                    vc.parse_paper_audit_table(bad_lazy_tbl, strict_canonical=False)

            # Deeply nested blockquote with 20 lazy continuation lines AND 20 fully prefixed lines
            # at depths 4, 8, 16 must stay strictly single-pass O(N * depth)!
            deep_bq = "> > > > start\n" + "".join(f"cont line {k}\n" for k in range(20))
            orig_parse_blocks = vc._parse_blocks
            calls = [0]

            def counted_parse_blocks(*args, **kwargs):
                calls[0] += 1
                return orig_parse_blocks(*args, **kwargs)

            vc._parse_blocks = counted_parse_blocks
            try:
                doc_deep = vc.parse_markdown_document(deep_bq, strict_canonical=False)
            finally:
                vc._parse_blocks = orig_parse_blocks
            self.assertEqual(calls[0], 1)
            self.assertEqual(len(doc_deep["links"]), 0)

            orig_strip_bq = vc._strip_bq_prefix
            for depth in (4, 8, 16):
                prefix = "> " * depth
                prefixed_doc = "".join(f"{prefix}line {k}\n" for k in range(20))
                strip_calls = [0]

                def counted_strip(*args, **kwargs):
                    strip_calls[0] += 1
                    return orig_strip_bq(*args, **kwargs)

                vc._strip_bq_prefix = counted_strip
                try:
                    vc.parse_markdown_document(prefixed_doc, strict_canonical=True)
                finally:
                    vc._strip_bq_prefix = orig_strip_bq
                self.assertEqual(strip_calls[0], depth * 20)

            # Moderate 1: `> Note` or `- Note` directly before a §8 table absorbs the table into the
            # preceding container's paragraph (zero rendered table rows -> MUST fail under both modes!).
            for lead_prefix in ("> Note\n", "- Note\n"):
                absorbed_tbl = (
                    "## 8. 机器可核查总账（Audit Table）\n"
                    + lead_prefix
                    + "| 编号 | 包 | 完整定理名 | 公理 | 源码锚点 | 精确前提与已证核心结论 |\n"
                    + "|---|---|---|---|---|---|\n"
                    + "| `S1.1` | `EA1` | `A.t` | `[]` | [f.lean#L1](f.lean#L1) | note |\n"
                )
                with self.assertRaisesRegex(RuntimeError, r"Disallowed lazy continuation line"):
                    vc.parse_paper_audit_table(absorbed_tbl, strict_canonical=True)
                with self.assertRaisesRegex(RuntimeError, r"Missing rendered GFM table"):
                    vc.parse_paper_audit_table(absorbed_tbl, strict_canonical=False)

            # Moderate 2: `2. [Source](other.md)` after `> First.` or `- First.` starts a separate
            # ordered list (NOT lazy -> passes!); splitting `[proof\n2. details](missing.md)` produces 0 links!
            for lead_obs in ("> First observation.\n", "- First observation.\n"):
                md.write_text(lead_obs + "2. [Source](other.md)\n", encoding="utf-8")
                self.assertEqual(vc.verify_markdown_links(md, repo_root=td_path), 1)
            for lead_split in ("> [proof\n", "- [proof\n"):
                md.write_text(lead_split + "2. details](missing.md)\n", encoding="utf-8")
                self.assertEqual(vc.verify_markdown_links(md, repo_root=td_path), 0)
                self.assertEqual(vc.verify_markdown_links(md, repo_root=td_path, strict_canonical=False), 0)

            # Moderate 3: A fully quoted table following `> Note` without a blank line closes the
            # paragraph, forms a real GFM table, and closes the quote before an unquoted `[Source](other.md)`!
            quoted_after_note = (
                "> Note\n"
                "> | ColA | ColB |\n"
                "> |---|---|\n"
                "> | v1 | v2 |\n"
                "[Source](other.md)\n"
            )
            md.write_text(quoted_after_note, encoding="utf-8")
            parsed_q = vc.parse_markdown_document(quoted_after_note, strict_canonical=True)
            self.assertEqual(len(parsed_q["section_tables"]), 1)
            self.assertEqual(len(parsed_q["section_tables"][0]["rows"]), 1)
            self.assertEqual(vc.verify_markdown_links(md, repo_root=td_path), 1)

            # Round 17 regressions:
            # 1. `- - -` is a thematic break (NOT 3 nested list items!), so a 6-space-indented table
            #    after `- - -` is an indented code block (0 §8 rows -> fails under both modes!).
            hr_then_ind6 = (
                "## 8. 机器可核查总账（Audit Table）\n"
                "- - -\n"
                "      | 编号 | 包 | 完整定理名 | 公理 | 源码锚点 | 精确前提与已证核心结论 |\n"
                "      |---|---|---|---|---|---|\n"
                "      | `S1.1` | `EA1` | `A.t` | `[]` | [f.lean#L1](f.lean#L1) | note |\n"
            )
            with self.assertRaisesRegex(RuntimeError, r"Disallowed indented code block"):
                vc.parse_paper_audit_table(hr_then_ind6, strict_canonical=True)
            with self.assertRaisesRegex(RuntimeError, r"Missing rendered GFM table"):
                vc.parse_paper_audit_table(hr_then_ind6, strict_canonical=False)

            # 2. 4-space-indented table header after `Note` must fail under BOTH modes!
            ind4_hdr = (
                "## 8. 机器可核查总账（Audit Table）\n"
                "Note\n"
                "    | 编号 | 包 | 完整定理名 | 公理 | 源码锚点 | 精确前提与已证核心结论 |\n"
                "|---|---|---|---|---|---|\n"
                "| `S1.1` | `EA1` | `A.t` | `[]` | [f.lean#L1](f.lean#L1) | note |\n"
            )
            with self.assertRaisesRegex(RuntimeError, r"Disallowed 4\+ column indented paragraph continuation"):
                vc.parse_paper_audit_table(ind4_hdr, strict_canonical=True)
            with self.assertRaisesRegex(RuntimeError, r"Missing rendered GFM table"):
                vc.parse_paper_audit_table(ind4_hdr, strict_canonical=False)

            # 3. `01.` ordered list marker interrupts a paragraph per CommonMark §5.2!
            md.write_text("prefix `\n01. [S1.1](other.md) `\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Citation ID link .* must target its pinned \.lean#L<line>"):
                vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path, repo_root=td_path)
            with self.assertRaisesRegex(RuntimeError, r"Citation ID link .* must target its pinned \.lean#L<line>"):
                vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path, repo_root=td_path, strict_canonical=False)

            # 4. Pipe-free body rows in an open GFM table stay separate table rows (no cross-row backtick hiding!).
            md.write_text("| a | b |\n|---|---|\nrow1 `\n[S1.1](other.md) `\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Citation ID link .* must target its pinned \.lean#L<line>"):
                vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path, repo_root=td_path)
            with self.assertRaisesRegex(RuntimeError, r"Citation ID link .* must target its pinned \.lean#L<line>"):
                vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path, repo_root=td_path, strict_canonical=False)

            # 5. One-column GFM tables (`| a |` over `|---|`) are recognized as real tables!
            md.write_text("| a |\n|---|\n| ` |\n| [S1.1](other.md) ` |\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Citation ID link .* must target its pinned \.lean#L<line>"):
                vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path, repo_root=td_path)
            with self.assertRaisesRegex(RuntimeError, r"Citation ID link .* must target its pinned \.lean#L<line>"):
                vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path, repo_root=td_path, strict_canonical=False)

            # Ambiguous pipeless colon delimiter (`:---`) rejected in strict canonical mode!
            md.write_text("Header\n:---\nbody\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Disallowed ambiguous pipeless GFM table delimiter"):
                vc.verify_markdown_links(md, repo_root=td_path)

            # Round 18 regressions:
            # 1. Bare-pipe body row `|` keeps an open GFM table open (padded empty cells, never closes table!).
            md.write_text(
                "| a | b |\n|---|---|\n|\n| ` | x |\n| [S1.1](other.md) | y |\n| ` | z |\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, r"Citation ID link .* must target its pinned \.lean#L<line>"):
                vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path, repo_root=td_path)
            with self.assertRaisesRegex(RuntimeError, r"Citation ID link .* must target its pinned \.lean#L<line>"):
                vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path, repo_root=td_path, strict_canonical=False)

            # 2. CommonMark §2.2 tab-stop column tracking across blockquote & list containers!
            for tab_fence_md in (
                "> ```\n> code\n> \t```\n> [S1.1](other.md)\n> ```\n",
                " > ```\n > code\n > \t```\n > [S1.1](other.md)\n > ```\n",
                ">> ```\n>> code\n>> \t```\n>> [S1.1](other.md)\n>> ```\n",
                "- ```\n  code\n  \t```\n  [S1.1](other.md)\n  ```\n",
                "1. ```\n   code\n   \t```\n   [S1.1](other.md)\n   ```\n",
            ):
                md.write_text(tab_fence_md, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, r"Unclosed fenced code block|Citation ID link"):
                    vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path, repo_root=td_path)
                with self.assertRaisesRegex(RuntimeError, r"Citation ID link .* must target its pinned \.lean#L<line>"):
                    vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path, repo_root=td_path, strict_canonical=False)

            # Valid tab-separated list inside blockquote (`> -\tfoo\n>   bar`) must NOT be falsely rejected as lazy!
            md.write_text("> -\tfoo\n>   [ok](other.md)\n", encoding="utf-8")
            self.assertEqual(vc.verify_markdown_links(md, repo_root=td_path), 1)

            # 3. Pipeless 1-column header (`Header\n|---|`) rejected in strict mode & kept as paragraph in non-strict!
            md.write_text("Header\n|---|\n[S1.1\n](other.md)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Disallowed ambiguous pipeless GFM table header"):
                vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path, repo_root=td_path)
            with self.assertRaisesRegex(RuntimeError, r"(?s)Citation ID link .* must target its pinned \.lean#L<line>"):
                vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path, repo_root=td_path, strict_canonical=False)

            # Formatted labels (`**`LivingDance`**`) and redirected citation IDs (`[S1.1](other.md)`) must fail!
            md.write_text("[**`real_thm`**](Sample.lean#L3)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"lands on 'other_thm', expected 'real_thm'"):
                vc.verify_markdown_links(md, min_lean_links=1)

            md.write_text("[`S1.1`](other.md)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Citation ID link .* must target its pinned \.lean#L<line>"):
                vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path)

            # Unrecognized prose labels pointing to `.lean#L...` must NOT count toward `min_lean_links`.
            md.write_text("[see proof here](Sample.lean#L2)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Too few validated Lean declaration links"):
                vc.verify_markdown_links(md, min_lean_links=1)

            # Markdown `#L...` line bounds must NOT count U+2028 as a newline!
            u2028_md = td_path / "one_line.md"
            u2028_md.write_text("alpha\u2028beta\n", encoding="utf-8")
            md.write_text("[bad](one_line.md#L2)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Broken markdown anchor one_line\.md#L2"):
                vc.verify_markdown_links(md)
            md.write_text("[ok](one_line.md#L1)\n", encoding="utf-8")
            self.assertEqual(vc.verify_markdown_links(md), 1)

            # Headings inside fenced code blocks must NOT satisfy `#fragment`,
            # headings with inline code (`# `LivingDance``) MUST preserve visible text (`#livingdance`),
            # YAML front-matter HTML IDs must NOT satisfy anchors, duplicate headings accept `#title-1`,
            # cross-file `.md#fragment` and `#L...` line ranges must be bounds-checked!
            md.write_text("```md\n# Phantom\n```\n[bad](#phantom)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Broken markdown anchor #phantom"):
                vc.verify_markdown_links(md)

            md.write_text("---\ntitle: <a id=\"hidden\"></a>\n---\n# Real\n[bad](#hidden)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Broken markdown anchor #hidden"):
                vc.verify_markdown_links(md, strict_canonical=False)

            md.write_text("# `LivingDance`\n[ok](#livingdance)\n", encoding="utf-8")
            self.assertEqual(vc.verify_markdown_links(md), 1)

            md.write_text("[bad](other.md#absent-heading)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Broken markdown anchor other\.md#absent-heading"):
                vc.verify_markdown_links(md)

            md.write_text("[bad](other.md#L999999)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Broken markdown anchor other\.md#L999999"):
                vc.verify_markdown_links(md)

            md.write_text("[bad](other.md#L2-L1)\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Broken markdown anchor other\.md#L2-L1"):
                vc.verify_markdown_links(md)

            md.write_text(
                "# Title\n## Title\n[dup](#title-1) · [cross](other.md#target-heading) · [line](other.md#L1-L2)\n",
                encoding="utf-8",
            )
            self.assertEqual(vc.verify_markdown_links(md), 3)

            md.write_text("[`real_thm`](Sample.lean#L2) · [`S1.1`](Sample.lean#L2)\n", encoding="utf-8")
            self.assertEqual(vc.verify_markdown_links(md, by_id=by_id, lean_root=td_path, min_lean_links=2), 2)

    def test_6_rejects_unclosed_comment_and_partial_std3_axioms(self) -> None:
        with self.assertRaisesRegex(RuntimeError, r"Unclosed block comment"):
            vc.strip_lean_comments("/- unclosed\ntheorem ok : True := trivial\n")

        self.assertEqual(vc.axiom_tag_for([]), "[]")
        self.assertEqual(vc.axiom_tag_for(["Classical.choice", "Quot.sound", "propext"]), "Std 3")
        with self.assertRaisesRegex(RuntimeError, r"Unexpected non-empty axiom subset"):
            vc.axiom_tag_for(["propext"])

    def test_7_expected_anchor_binding_covers_all_38_distinct_theorems(self) -> None:
        self.assertEqual(len(vc.EXPECTED_ANCHOR_BINDING), 38)
        self.assertEqual(len(set(vc.EXPECTED_ANCHOR_BINDING.values())), 38)
        self.assertEqual(vc.EXPECTED_ANCHOR_BINDING["S1.1"][0], "EA1")
        self.assertEqual(vc.EXPECTED_ANCHOR_BINDING["S2.7"][0], "EA2")
        self.assertEqual(vc.EXPECTED_ANCHOR_BINDING["S5.8"][0], "EA3")


if __name__ == "__main__":
    unittest.main()
