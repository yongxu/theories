"""Unit tests for `papers/paperkit` (`-B -O`-safe, zero bare `assert`)."""
from __future__ import annotations

import ast
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from papers.paperkit import citations, lean, markdown, receipts  # noqa: E402


class PaperkitTests(unittest.TestCase):
    def test_zero_bare_asserts_in_paperkit(self) -> None:
        pkg_dir = REPO_ROOT / "papers/paperkit"
        for py_file in sorted(pkg_dir.rglob("*.py")):
            tree = ast.parse(py_file.read_text(encoding="utf-8"), filename=str(py_file))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, msg=f"Bare assert in {py_file}")

    def test_lean_mask_and_header_signature(self) -> None:
        src = (
            "/- outer /- inner -/ -/\n"
            "-- sorry\n"
            "theorem demo (h : (let z := 1; z = 1)) :\n"
            "  let x := (let y := 2; y)\n"
            "  \"a := b\" = \"a := b\" := by rfl\n"
        )
        cleaned = lean.mask(src, mask_strings=True, strict=True)
        self.assertEqual(len(cleaned), len(src))
        self.assertEqual(cleaned.count("\n"), src.count("\n"))
        self.assertIsNone(lean.FORBIDDEN_TOKENS_RE.search(cleaned))
        sig = lean.header_signature(src, 3, strict_delims=True)
        self.assertEqual(
            sig,
            'theorem demo (h : (let z := 1; z = 1)) : let x := (let y := 2; y) "a := b" = "a := b"',
        )

    def test_lean_find_decl_handles_line_shift(self) -> None:
        lines = [
            "-- comment",
            "namespace Foo",
            "theorem bar : True := trivial",
            "end Foo",
        ]
        at_line, hits = lean.find_decl(lines, "theorem", "Foo.bar", expected_line=3)
        self.assertTrue(at_line)
        self.assertEqual(hits, [3])
        at_line2, hits2 = lean.find_decl(lines, "theorem", "Foo.bar", expected_line=10)
        self.assertFalse(at_line2)
        self.assertEqual(hits2, [3])

    def test_receipts_supports_list_and_dict_modules(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            lean_root = root / "lean"
            lean_root.mkdir()
            src = lean_root / "Foo.lean"
            src.write_text("theorem t1 : True := trivial\n", encoding="utf-8")
            sha = lean.sha256_file(src)

            r_list = root / "r_list.json"
            r_list.write_text(
                json.dumps(
                    {
                        "status": "passed",
                        "toolchain": lean.EXPECTED_TOOLCHAIN,
                        "source_paths": {"Foo": "Foo.lean"},
                        "source_sha256": {"Foo": sha},
                        "modules": [
                            {
                                "module": "Foo",
                                "kernel_checked": True,
                                "declarations": [{"name": "Foo.t1", "kind": "theorem", "axioms": []}],
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )
            errs1: list[str] = []
            _d1, m1 = receipts.load_receipt("r_list.json", repo_root=root, lean_root=lean_root, errors=errs1)
            self.assertEqual(errs1, [])
            self.assertEqual(m1["Foo.t1"], ("theorem", []))

            r_dict = root / "r_dict.json"
            r_dict.write_text(
                json.dumps(
                    {
                        "status": "passed",
                        "toolchain": lean.EXPECTED_TOOLCHAIN,
                        "modules": {
                            "Foo": {
                                "file": "Foo.lean",
                                "sha256": sha,
                                "authored_theorems": {"Foo.t1": ["propext"]},
                            }
                        },
                    }
                ),
                encoding="utf-8",
            )
            errs2: list[str] = []
            _d2, m2 = receipts.load_receipt("r_dict.json", repo_root=root, lean_root=lean_root, errors=errs2)
            self.assertEqual(errs2, [])
            self.assertEqual(m2["Foo.t1"], ("theorem", ["propext"]))

    def test_markdown_canonical_and_links(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td).resolve()
            lean_file = root / "Target.lean"
            lean_file.write_text("theorem demo : True := trivial\n", encoding="utf-8")
            md = root / "doc.md"
            md.write_text("# Top\n\nSee [Target.lean#L1](Target.lean#L1).\n", encoding="utf-8")
            cnt = markdown.verify_markdown_links(md, repo_root=root, check_git_tracked=False)
            self.assertEqual(cnt, 1)

            bad = root / "bad.md"
            bad.write_text("---\ntitle: bad\n---\n# Top\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                markdown.parse_markdown_document(bad.read_text(encoding="utf-8"), strict_canonical=True)

    def test_citations_from_manifest_v2_and_gate_line_shift(self) -> None:
        p6_manifest = REPO_ROOT / "papers/multilevel-optimal-codes/companion/CITATION-MANIFEST.json"
        data = json.loads(p6_manifest.read_text(encoding="utf-8"))
        anchors = citations.from_manifest_v2(data)
        self.assertEqual(len(anchors), 221)
        res = citations.verify_anchors(
            anchors,
            gate_mode=False,
            repo_root=REPO_ROOT,
            lean_root=REPO_ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean",
            label="PP3",
        )
        self.assertEqual(res["status"], "passed")
        self.assertEqual(res["citations_verified"], 221)


if __name__ == "__main__":
    unittest.main()
