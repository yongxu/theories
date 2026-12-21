"""Bounded source cases. The separate Git replay checks the two real snapshots."""
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from wen.bridges import recheck_citations as citations  # noqa: E402


class CitationTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        self.enterContext(patch.object(citations, "ROOT", root))
        self.original = {}
        for key, (name, path, line, _) in citations.CITATIONS.items():
            namespace, local = name.rsplit(".", 1)
            source = ("namespace " + namespace + "\n" * (line - 1)
                      + f"def {local} : Nat := 0\nend {namespace}\n")
            self.original[path] = source.encode()
            file = root / path
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_text(source, encoding="utf-8")
            if key == "quote":
                self.quote = file
                self.text = source
        self.enterContext(patch.object(citations, "show", side_effect=self.old))

    def old(self, revision, path):
        self.assertEqual(revision, citations.BEFORE)
        return self.original[path]

    def run_cli(self, *args, status=0):
        with redirect_stdout(io.StringIO()) as out:
            self.assertEqual(citations.main(args), status)
        return out.getvalue()

    def test_same_name_elsewhere_does_not_retarget_the_excerpt(self):
        hint = citations.ROOT / citations.CITATIONS["quote"][3]
        hint.parent.mkdir(parents=True, exist_ok=True)
        hint.write_text("\n".join(filter(None, self.text.splitlines())), encoding="utf-8")
        self.quote.write_text(self.text.replace("def wellStratified", "def unrelated"),
                              encoding="utf-8")
        pair = json.loads(self.run_cli("--live"))["bundle"]
        self.assertEqual([row["answer"] for row in pair["before"]["rows"]], [True, True])
        moved, stable = pair["current"]["rows"]
        self.assertEqual(moved["values"], {"header": True, "file": False})
        self.assertIs(moved["answer"], False)
        self.assertIs(stable["answer"], True)
        text = self.run_cli("--excerpts", status=1)
        self.assertIn("Carrier.lean:2", text)
        self.assertNotIn("def unrelated", text)
        self.assertNotIn("def wellStratified", text)
        self.assertIn("def groundingIffUniversalTransfer", text)
        self.assertIn("def groundingIffUniversalTransfer", self.run_cli("--excerpts", "transfer"))

    def test_changed_line_or_header_or_ambiguity_blocks_excerpts(self):
        for text in ("\n" + self.text, self.text.replace("Nat := 0", "Bool := false"),
                     self.text + self.text, self.text.replace("def well", "-- def well")):
            self.quote.write_text(text, encoding="utf-8")
            self.assertNotIn("def wellStratified", self.run_cli("--excerpts", "quote", status=1))

    def test_false_premise_does_not_license_an_excerpt(self):
        self.quote.write_text(self.text.replace("Nat := 0", "Bool := false"), encoding="utf-8")
        changed, stable = json.loads(self.run_cli("--live"))["bundle"]["current"]["rows"]
        self.assertIs(changed["values"]["header"], False)
        self.assertIs(changed["answer"], False)
        self.assertIs(stable["answer"], True)
        text = self.run_cli("--excerpts", status=1)
        self.assertNotIn("def wellStratified", text)
        self.assertIn("def groundingIffUniversalTransfer", text)

    def test_header_not_body_or_file_identity(self):
        self.quote.write_text(self.text.replace(":= 0", ":= 1"), encoding="utf-8")
        row = json.loads(self.run_cli("--live"))["bundle"]["current"]["rows"][0]
        self.assertEqual(row["values"], {"header": True, "file": False})
        self.assertIs(row["answer"], True)
        text = self.run_cli("--excerpts", "quote")
        self.assertIn("def wellStratified : Nat", text)
        self.assertNotIn(":= 1", text)

    def test_missing_current_file_keeps_other_row_and_marks_unknown(self):
        self.quote.unlink()
        missing, stable = json.loads(self.run_cli("--live"))["bundle"]["current"]["rows"]
        self.assertIsNone(missing["answer"])
        self.assertIsNone(missing["values"]["header"])
        self.assertIs(stable["answer"], True)
        self.assertIn("def groundingIffUniversalTransfer", self.run_cli("--excerpts", status=1))
