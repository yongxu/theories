"""Synthetic source and document pairs only."""
from contextlib import redirect_stderr, redirect_stdout
import io
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from wen.bridges import named_links as links  # noqa: E402

DOC = Path("docs/guide.md")
SOURCE = Path("formal/Dao/A.lean")


def link(name="ask", line=1, path="../formal/Dao/A.lean"):
    return f"[`{name}`]({path}#L{line})"


class NamedLinksTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.source = self.root / SOURCE
        self.source.parent.mkdir(parents=True)
        self.source.write_text("def ask : Nat := 1\n", encoding="utf-8")
        self.doc = self.root / DOC
        self.doc.parent.mkdir()

    def inspect(self, markdown):
        self.doc.write_text(markdown, encoding="utf-8")
        return links.inspect_links(self.root, DOC)

    def test_old_line_now_names_another_declaration(self):
        source = ("namespace Dao.Lab\nsection LabNotes\n"
                  "structure Box where\n  ask : Nat\n"
                  "@[simp] private theorem ask : True := by trivial\n"
                  "end LabNotes\nend Dao.Lab\n")
        self.source.write_text(source, encoding="utf-8")
        prefix = "已核 " + link("Dao.Lab.Box", 3) + "，另查 "
        markdown = "引文\n" + prefix + link("Lab.ask", 3)
        stable, moved = self.inspect(markdown)
        self.assertEqual((stable["status"], stable["column"], stable["target"]), ("same", 4, 3))
        self.assertEqual(moved, dict(doc=DOC.as_posix(), line=2, column=len(prefix) + 1,
                                     path=SOURCE.as_posix(), label="Lab.ask", cited=3,
                                     status="moved", target=5, reason=moved["reason"]))
        self.assertTrue(moved["reason"])
        self.assertEqual(self.doc.read_text(encoding="utf-8"), markdown)
        self.assertEqual(self.source.read_text(encoding="utf-8"), source)

    def test_qualifiers_and_duplicate_names(self):
        text = ("namespace A\nlemma X.证₁' : True := trivial\nend A\n"
                "namespace B\ndef X.证₁' := 0\nend B\n"
                "def ask := 0\ndef ask := 1\n")
        self.source.write_text(text, encoding="utf-8")
        rows = self.inspect(" ".join(link(s, 2) for s in ("证₁'", "X.证₁'", "A.X.证₁'", "ask", "证₁")))
        self.assertEqual([r["target"] for r in rows], [None, None, 2, None, None])
        self.assertEqual([r["status"] for r in rows], ["unknown", "unknown", "same", "unknown", "unknown"])
        self.source.write_text("def ask := 1\ndef X.ask := 2\n", encoding="utf-8")
        self.assertEqual(self.inspect(link())[0]["status"], "unknown")

    def test_comments_literals_fields_and_sections_are_not_declarations(self):
        text = ('namespace A.B\nnoncomputable section\n'
                '/- /- nested -/\nlemma ask : True := trivial\n-/\n'
                'def s := "text\ndef ask := 4\n"\n-- theorem ask\n'
                'structure Container where\n  field : Nat\n'
                'abbrev _root_.ask := Nat\nend\nend A.B\n')
        self.assertEqual(links.declarations(text), [("A.B.s", 6), ("A.B.Container", 10), ("ask", 12)])

    def test_no_guessing_label_or_file(self):
        self.source.write_text("def A.lean := 0\n", encoding="utf-8")
        self.source.with_name("B.lean").write_text("def ask := 0\n", encoding="utf-8")
        rows = self.inspect(" ".join(link(s) for s in ("A.lean", "A.lean + ask", "ask", "lean!")))
        self.assertEqual([r["status"] for r in rows], ["unknown"] * 4)
        self.assertTrue(all(r["target"] is None and r["reason"] for r in rows))

    def test_unsafe_or_missing_source_is_never_followed(self):
        other = self.source.parent.parent / "A.lean"
        other.write_text("def ask := 2\n", encoding="utf-8")
        self.source.with_name("Alias.lean").symlink_to(other)
        paths = [str(self.source), "../formal/A.lean", "../../formal/Dao/A.lean",
                 "../formal/Dao/Alias.lean", "../formal/Dao/Absent.lean", "../formal/Dao/../A.lean"]
        rows = self.inspect(" ".join(link(path=p) for p in paths) + " " + link(line=0))
        self.assertEqual([r["status"] for r in rows], ["unknown"] * (len(paths) + 1))

    def test_broken_or_unsupported_source_is_unknown(self):
        for tail in (b"\xff", b"/- unterminated", b"end Bogus",
                     b"theorem\nask : True := trivial", b"def X := 1 def Y.ask := 2"):
            with self.subTest(tail=tail):
                self.source.write_bytes(b"def ask := 0\n" + tail)
                self.assertEqual(self.inspect(link())[0]["status"], "unknown")

    def test_literal_examples_do_not_count(self):
        s = link()
        text = (f"~~~markdown\n{s}\n~~~\n````\n```\n{s}\n````\n"
                f"<!--\n{s}\n-->\n    {s}\n!{s} ``{s}`` \\{s}\n{s}")
        rows = self.inspect(text)
        self.assertEqual([(r["line"], r["status"]) for r in rows], [(13, "same")])

    def test_cli_status_and_empty_documents(self):
        self.enterContext(patch.object(links, "ROOT", self.root))
        self.enterContext(redirect_stderr(io.StringIO()))
        empty = DOC.with_name("empty.md")
        (self.root / empty).write_text("", encoding="utf-8")
        for text, status in [(link(), 0), (link(line=2), 1), (link("absent"), 1)]:
            self.doc.write_text(text, encoding="utf-8")
            with redirect_stdout(io.StringIO()) as out:
                self.assertEqual(links.main([str(empty), str(DOC)]), status)
            self.assertEqual(len(json.loads(out.getvalue())), 1)
        self.assertIn(str(empty), sys.stderr.getvalue())
        self.doc.write_bytes(b"\xff")
        for args in ([], [str(empty)], [str(DOC)], [str(self.doc)], ["../other.md"], [str(SOURCE)]):
            with self.assertRaises(SystemExit) as exc:
                links.main(args)
            self.assertEqual(exc.exception.code, 2)
