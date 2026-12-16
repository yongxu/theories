#!/usr/bin/env python3
"""Optimized-Python regression and tamper tests; never mutates Lean sources."""
from contextlib import redirect_stdout, redirect_stderr
from copy import deepcopy
import importlib.util
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import uuid

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('es1_paper13_citations_' + uuid.uuid4().hex, HERE / 'verify_citations.py')
if spec is None or spec.loader is None:
    raise RuntimeError('Cannot load Paper 13 verifier')
vc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(vc)


class CitationTests(unittest.TestCase):
    def test_nested_comments_strings_offsets(self):
        src = 'foo/- outer /- inner -/ -/bar\n-- axiom\ntheorem ok : True := by trivial\n"sorry \\" admit"\n'
        clean = vc.strip_lean_comments(src)
        self.assertEqual(len(clean), len(src))
        self.assertEqual(clean.count('\n'), src.count('\n'))
        self.assertEqual(clean.split()[:2], ['foo', 'bar'])
        self.assertIsNone(vc.FORBIDDEN.search(clean))
        self.assertIsNotNone(vc.FORBIDDEN.search(vc.strip_lean_comments(src + 'axiom bad : False')))
        with self.assertRaisesRegex(RuntimeError, 'Unclosed block comment'):
            vc.strip_lean_comments('/- outer /- inner -/')
        with self.assertRaisesRegex(RuntimeError, 'Unclosed string'):
            vc.strip_lean_comments('"unterminated')

    def test_nested_let_header(self):
        src = 'theorem foo (h : (let z := 2; z = 2)) :\n let x := (let y := 1; y)\n let q := x + 1\n q = 2 := by rfl\n'
        self.assertEqual(vc.extract_complete_header_signature(src, 1),
                         'theorem foo (h : (let z := 2; z = 2)) : let x := (let y := 1; y) let q := x + 1 q = 2')
        sig = vc.extract_complete_header_signature('theorem text : "a := b" = "a := b" := rfl', 1)
        self.assertEqual(sig, 'theorem text : "a := b" = "a := b"')

    def test_equation_header(self):
        src = 'theorem shift (n : Nat) : ∀ k : Nat, k = k\n | 0 => rfl\n | k + 1 => rfl\n'
        self.assertEqual(vc.extract_complete_header_signature(src, 1),
                         'theorem shift (n : Nat) : ∀ k : Nat, k = k')

    def test_duplicate_audit_id(self):
        row = '| `E1.1` | `A.b`<br>[f:L1](f#L1) | `[]` | p | q | r |\n'
        with self.assertRaisesRegex(RuntimeError, 'Duplicate ID'):
            vc.parse_paper_audit_table(row + row)

    def test_live_strict_and_gate(self):
        for flag in ('--strict-lines', '--gate'):
            with self.subTest(flag=flag):
                output = io.StringIO()
                with redirect_stdout(output):
                    self.assertEqual(vc.main([flag]), 0)
                data = json.loads(output.getvalue())
                self.assertEqual(data['status'], 'passed')
                self.assertEqual(data['citations_verified'], 36)
                self.assertEqual(data['verified_anchors'], 36)
                self.assertEqual((data['zero_axiom_anchors'], data['mathlib_std3_anchors']), (25, 11))
                self.assertEqual(data['receipt_sha256'], vc.RECEIPT_SHA256)

    def check_manifest_tamper(self, change, message):
        data = deepcopy(json.loads(vc.CITATIONS_PATH.read_text()))
        change(data)
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / 'citations.json'
            path.write_text(json.dumps(data))
            with patch.object(vc, 'CITATIONS_PATH', path):
                with self.assertRaisesRegex(RuntimeError, message):
                    vc.verify()

    def test_duplicate_manifest_id(self):
        self.check_manifest_tamper(lambda d: d['anchors'].append(d['anchors'][0]), 'Duplicate ID')

    def test_nonexistent_source(self):
        self.check_manifest_tamper(lambda d: d['anchors'][0].update(file='missing/Ghost.lean'), 'Citation file mismatch')

    def test_mismatched_manifest_receipt(self):
        self.check_manifest_tamper(lambda d: d.update(receipt_sha256='0' * 64), 'Manifest receipt mismatch')

    def test_live_receipt_byte_tamper(self):
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / 'receipt.json'
            path.write_bytes(vc.RECEIPT_PATH.read_bytes() + b'\n')
            with patch.object(vc, 'RECEIPT_PATH', path):
                with self.assertRaisesRegex(RuntimeError, 'Receipt SHA-256 mismatch'):
                    vc.verify()
                with redirect_stderr(io.StringIO()), redirect_stdout(io.StringIO()):
                    self.assertEqual(vc.main(['--gate']), 1)

    def test_signature_line_axiom_and_name_tampers(self):
        cases = [('header_signature', 'theorem truncated : True', 'Complete header signature'),
                 ('line', 1, 'Exact source line'), ('axioms', ['propext'], 'Exact axioms'),
                 ('full_name', 'EvolutionaryWay.wrong', 'Anchor identity')]
        for key, value, message in cases:
            with self.subTest(key=key):
                self.check_manifest_tamper(lambda d: d['anchors'][0].update({key: value}), message)

    def test_audit_line_and_extra_column_rejected(self):
        raw = vc.PAPER_PATH.read_text()
        a = json.loads(vc.CITATIONS_PATH.read_text())['anchors'][0]
        changed = raw.replace(f"{a['module']}.lean:L{a['line']}", f"{a['module']}.lean:L1")
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / 'paper.md'
            path.write_text(changed)
            with patch.object(vc, 'PAPER_PATH', path):
                with self.assertRaisesRegex(RuntimeError, 'Audit displayed line'):
                    vc.verify()
        with self.assertRaisesRegex(RuntimeError, 'six columns'):
            vc.parse_paper_audit_table('| `E1.1` | x | y | z | a | b | extra |')

    def test_broken_relative_link(self):
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / 'links.md'
            path.write_text('[missing](does-not-exist.md)\n')
            with patch.object(vc, 'REPO_ROOT', path.parent.resolve()):
                with self.assertRaisesRegex(RuntimeError, 'Broken relative link'):
                    vc.verify_markdown_links(path)

    def test_paper_s0_receipt_digest_tamper(self):
        raw = vc.PAPER_PATH.read_text()
        stmt = f'[既有机检收据](companion/PROVENANCE.md)，文件 SHA-256 为 `{vc.RECEIPT_SHA256}`'
        bad_stmt = f'[既有机检收据](companion/PROVENANCE.md)，文件 SHA-256 为 `{"0" * 64}`'
        self.assertIn(stmt, raw)
        relocated = raw.replace(stmt, '（收据移出）', 1).replace('## 1. ', f'## 1. \n\n{stmt}\n\n', 1)
        relocated_indented = raw.replace(stmt, '（收据移出）', 1).replace('## 1. ', f'  ## 1. \n\n{stmt}\n\n', 1)
        relocated_single_hyphen_setext = raw.replace(stmt, '（收据移出）', 1).replace('## 1. ', f'下一节\n-\n\n{stmt}\n\n## 1. ', 1)
        relocated_multi_hyphen_setext = raw.replace(stmt, '（收据移出）', 1).replace('## 1. ', f'下一节\n---\n\n{stmt}\n\n## 1. ', 1)
        relocated_after_comment_h2 = raw.replace(stmt, '（收据移出）', 1).replace('## 1. ', f'text <!-- note\n## 下一节 -->\n\n{stmt}\n\n## 1. ', 1)
        relocated_fullwidth_marker_h2 = raw.replace(stmt, '（收据移出）', 1).replace('## 1. ', f'前文一行\n１. 示例\n   ## 新节\n\n{stmt}\n\n## 1. ', 1)
        html_commented = raw.replace(stmt, f'<!-- {stmt} -->', 1)
        indented_code_block = raw.replace(stmt, f'\n\n    {stmt}\n\n', 1)
        spaced_dash_hr_indented = raw.replace(stmt, f'\n\n- - -\n    {stmt}\n\n', 1)
        spaced_star_hr_indented = raw.replace(stmt, f'\n\n* * *\n    {stmt}\n\n', 1)
        space_tab_code_block = raw.replace(stmt, f'\n\n \t{stmt}\n\n', 1)
        bq_fenced_code_block = raw.replace(stmt, f'\n\n> ```\n> {stmt}\n> ```\n\n', 1)
        bq_nested_fence_marker = raw.replace(stmt, f'\n\n> ~~~\n> > ~~~\n> {stmt}\n> ~~~\n\n', 1)
        list_fence_code_block = raw.replace(stmt, f'\n\n- ~~~\n  {stmt}\n  ~~~\n\n', 1)
        ordered_01_dot_fence = raw.replace(stmt, f'\n\n前文一行\n01. ~~~\n    {stmt}\n    ~~~\n\n', 1)
        ordered_01_paren_fence = raw.replace(stmt, f'\n\n前文一行\n01) ~~~\n    {stmt}\n    ~~~\n\n', 1)
        link_ref_def_receipt = raw.replace(stmt, f'\n\n[ref]: /url "{stmt}"\n\n', 1)
        multiline_link_ref_title = raw.replace(stmt, f'\n\n[ref]: citations.json\n"{stmt}"\n\n', 1)
        multiline_link_ref_dest_title = raw.replace(stmt, f'\n\n[ref]:\ncitations.json\n"{stmt}"\n\n', 1)
        link_ref_bs_space_hex = raw.replace('## 1. ', f'[ref]: https://example.org/\\ {"e" * 64}\n\n## 1. ', 1)
        link_ref_bs_nl_hex = raw.replace('## 1. ', f'[ref]: https://example.org/\\\n{"d" * 64}\n\n## 1. ', 1)
        link_ref_angle_bs_nl_hex = raw.replace('## 1. ', f'[ref]: <https://example.org/\\\n{"c" * 64}>\n\n## 1. ', 1)
        unmatched_inline_comment_hex = raw.replace('## 1. ', f'核验 <!-- {"e" * 64}\n\n完成 -->\n\n## 1. ', 1)
        bq_lazy_code_span = raw.replace(stmt, f'\n\n> ``前缀\n{stmt}\n后缀``\n\n', 1)
        list_lazy_code_span = raw.replace(stmt, f'\n\n- ``前缀\n{stmt}\n后缀``\n\n', 1)
        multiline_code_span = raw.replace(stmt, f'``前缀\n{stmt}\n后缀``', 1)
        escaped_link_bracket = raw.replace(stmt, '\\' + stmt, 1)
        comment_spliced_link = raw.replace(
            '[既有机检收据](companion/PROVENANCE.md)',
            '[既有机检收据]<!-- annotation -->(companion/PROVENANCE.md)',
            1,
        )
        html_block_receipt = raw.replace(stmt, f'\n\n<pre>\n{stmt}\n</pre>\n\n', 1)
        html_attr_receipt = raw.replace(stmt, f'<span title="{stmt}">x</span>', 1)
        block_comment_before_receipt = raw.replace(stmt, f'示例 `前\n<!--\n后` 文本。\n{stmt}\n-->', 1)
        block_comment_after_backtick = raw + '\n示例 `前\n<!--\n后` 文本。\n'
        duplicate_conflict = raw.replace(stmt, f'{stmt}；另一版本：{bad_stmt}', 1)
        mixed_case_hex = raw.replace(stmt, f'{stmt}（冲突摘要 {"Ab" * 32}）', 1)
        cjk_adjacent_hex = raw.replace(stmt, f'{stmt}（冲突摘要{"f" * 64}）', 1)
        subhead_hex = raw.replace('## 1. ', f'### 0.1 冲突 {"a" * 64}\n\n## 1. ', 1)
        list_hr_hex = raw.replace('## 1. ', f'- 列表项\n---\n冲突 {"b" * 64}\n\n## 1. ', 1)
        unclosed_comment = raw + '\n<!-- unclosed comment\n'
        cases = (
            ('substituted', raw.replace(vc.RECEIPT_SHA256, '0' * 64, 1), 'Paper §0 receipt SHA-256 mismatch'),
            ('relocated_to_s1', relocated, 'Paper §0 receipt SHA-256 mismatch'),
            ('relocated_to_indented_s1', relocated_indented, 'Paper §0 receipt SHA-256 mismatch'),
            ('relocated_after_single_hyphen_setext', relocated_single_hyphen_setext, 'Paper §0 receipt SHA-256 mismatch'),
            ('relocated_after_multi_hyphen_setext', relocated_multi_hyphen_setext, 'Paper §0 receipt SHA-256 mismatch'),
            ('relocated_after_inline_comment_h2', relocated_after_comment_h2, 'Paper §0 receipt SHA-256 mismatch'),
            ('relocated_fullwidth_marker_h2', relocated_fullwidth_marker_h2, 'Paper §0 receipt SHA-256 mismatch'),
            ('hidden_in_html_comment', html_commented, 'Paper §0 receipt SHA-256 mismatch'),
            ('indented_code_block_in_s0', indented_code_block, 'Paper §0 receipt SHA-256 mismatch'),
            ('spaced_dash_hr_then_indented_code_in_s0', spaced_dash_hr_indented, 'Paper §0 receipt SHA-256 mismatch'),
            ('spaced_star_hr_then_indented_code_in_s0', spaced_star_hr_indented, 'Paper §0 receipt SHA-256 mismatch'),
            ('space_tab_code_block_in_s0', space_tab_code_block, 'Paper §0 receipt SHA-256 mismatch'),
            ('blockquote_fenced_code_in_s0', bq_fenced_code_block, 'Paper §0 receipt SHA-256 mismatch'),
            ('blockquote_nested_fence_marker_in_s0', bq_nested_fence_marker, 'Paper §0 receipt SHA-256 mismatch'),
            ('list_marker_fenced_code_in_s0', list_fence_code_block, 'Paper §0 receipt SHA-256 mismatch'),
            ('ordered_01_dot_fenced_code_in_s0', ordered_01_dot_fence, 'Paper §0 receipt SHA-256 mismatch'),
            ('ordered_01_paren_fenced_code_in_s0', ordered_01_paren_fence, 'Paper §0 receipt SHA-256 mismatch'),
            ('link_ref_def_receipt_in_s0', link_ref_def_receipt, 'Paper §0 receipt SHA-256 mismatch'),
            ('multiline_link_ref_title_in_s0', multiline_link_ref_title, 'Paper §0 receipt SHA-256 mismatch'),
            ('multiline_link_ref_dest_title_in_s0', multiline_link_ref_dest_title, 'Paper §0 receipt SHA-256 mismatch'),
            ('link_ref_backslash_space_hex_in_s0', link_ref_bs_space_hex, 'Unexpected or conflicting SHA-256 digest in Paper §0'),
            ('link_ref_backslash_newline_hex_in_s0', link_ref_bs_nl_hex, 'Unexpected or conflicting SHA-256 digest in Paper §0'),
            ('link_ref_angle_backslash_newline_hex_in_s0', link_ref_angle_bs_nl_hex, 'Unexpected or conflicting SHA-256 digest in Paper §0'),
            ('unmatched_inline_comment_hex_in_s0', unmatched_inline_comment_hex, 'Unexpected or conflicting SHA-256 digest in Paper §0'),
            ('blockquote_lazy_multiline_code_span_in_s0', bq_lazy_code_span, 'Paper §0 receipt SHA-256 mismatch'),
            ('list_lazy_multiline_code_span_in_s0', list_lazy_code_span, 'Paper §0 receipt SHA-256 mismatch'),
            ('multiline_code_span_in_s0', multiline_code_span, 'Paper §0 receipt SHA-256 mismatch'),
            ('escaped_link_bracket_in_s0', escaped_link_bracket, 'Paper §0 receipt SHA-256 mismatch'),
            ('comment_spliced_link_in_s0', comment_spliced_link, 'Paper §0 receipt SHA-256 mismatch'),
            ('html_block_pre_receipt_in_s0', html_block_receipt, 'Paper §0 receipt SHA-256 mismatch'),
            ('html_attr_receipt_in_s0', html_attr_receipt, 'Paper §0 receipt SHA-256 mismatch'),
            ('block_comment_swallows_receipt_in_s0', block_comment_before_receipt, 'Paper §0 receipt SHA-256 mismatch'),
            ('block_comment_interrupts_backtick', block_comment_after_backtick, 'Unclosed HTML comment in manuscript'),
            ('conflicting_duplicate_in_s0', duplicate_conflict, 'Paper §0 receipt SHA-256 mismatch'),
            ('mixed_case_hex_in_s0', mixed_case_hex, 'Unexpected or conflicting SHA-256 digest in Paper §0'),
            ('cjk_adjacent_hex_in_s0', cjk_adjacent_hex, 'Unexpected or conflicting SHA-256 digest in Paper §0'),
            ('subsection_heading_hex_in_s0', subhead_hex, 'Unexpected or conflicting SHA-256 digest in Paper §0'),
            ('list_then_hr_hex_in_s0', list_hr_hex, 'Unexpected or conflicting SHA-256 digest in Paper §0'),
            ('unclosed_html_comment', unclosed_comment, 'Unclosed HTML comment in manuscript'),
        )
        for label, changed, message in cases:
            with self.subTest(case=label):
                self.assertNotEqual(changed, raw)
                with tempfile.TemporaryDirectory() as td:
                    path = Path(td) / 'paper.md'
                    path.write_text(changed)
                    with patch.object(vc, 'PAPER_PATH', path):
                        with self.assertRaisesRegex(RuntimeError, message):
                            vc.verify()
        for label, suffix in (
            ('fenced_literal_comment_opener', '\n```html\n<!-- literal\n```\n'),
            ('indented_literal_comment_opener', '\n\n附录：\n\n    <!-- literal\n'),
            ('list_nested_indented_literal_comment_opener', '\n\n        <!-- literal\n'),
            ('inline_literal_comment_opener', '\n示例 `<!--` 文本。\n'),
            ('multiline_inline_literal_comment_opener', '\n示例 `前\n文字 <!--\n后` 文本。\n'),
            ('comment_closed_on_heading_line', '\n\ntext <!-- note\n# -->\n'),
            ('ordinary_list_in_s0', ''),
            ('link_ref_trailing_prose_is_clickable', ''),
        ):
            with self.subTest(case=label):
                if label == 'ordinary_list_in_s0':
                    content = raw.replace('## 1. ', '- 普通列表项\n\n## 1. ', 1)
                elif label == 'link_ref_trailing_prose_is_clickable':
                    content = raw.replace(stmt, f'\n\n[ref]: citations.json {stmt}\n\n', 1)
                else:
                    content = raw + suffix
                with tempfile.TemporaryDirectory() as td:
                    path = Path(td) / 'paper.md'
                    path.write_text(content)
                    with patch.object(vc, 'PAPER_PATH', path):
                        self.assertEqual(vc.verify()['status'], 'passed')

    def test_line_range_link_bounds(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td).resolve()
            target = root / 'target.md'
            target.write_text('line1\nline2\nline3\n')
            links = root / 'links.md'
            with patch.object(vc, 'REPO_ROOT', root):
                links.write_text('[ok](target.md#L1-L3) [h1](target.md#law) [h2](target.md#normal-heading)\n')
                self.assertEqual(vc.verify_markdown_links(links), 3)
                for bad, msg in (
                    ('#L1-L999999', 'Bad line range link'),
                    ('#L3-L1', 'Bad line range link'),
                    ('#%4C999999', 'Bad line link'),
                    ('#L1-%4C999999', 'Bad line range link'),
                    ('#%4C-L3', 'Malformed line fragment'),
                    ('#L-L3', 'Malformed line fragment'),
                    ('#L1-L', 'Malformed line fragment'),
                    ('#L1-3', 'Malformed line fragment'),
                    ('#L', 'Malformed line fragment'),
                ):
                    with self.subTest(fragment=bad):
                        links.write_text(f'[bad](target.md{bad})\n')
                        with self.assertRaisesRegex(RuntimeError, msg):
                            vc.verify_markdown_links(links)


if __name__ == '__main__':
    unittest.main()
