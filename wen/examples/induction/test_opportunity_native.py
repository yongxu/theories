"""Check the record-only theorem and its one-lookup counterexample in native Wen."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import unittest

if __package__:
    from .take_replay import WEN
else:
    from take_replay import WEN


class OpportunityLaws(unittest.TestCase):
    source = Path(__file__).with_name("opportunity.wenz").read_text(encoding="utf-8")

    @classmethod
    def setUpClass(cls):
        if not Path(WEN).is_file():
            raise RuntimeError("build wen_m0 to check native terms")

    def explain(self, source, item):
        return subprocess.run(
            [WEN, "explain", "--wenz", "/dev/stdin", "--item", item, "--json"],
            input=source, text=True, capture_output=True, timeout=30)

    def test_laws(self):
        for item in ("尽查得读", "读得尽查", "尽查判", "一据可查", "四据可查",
                     "失据不可查", "只计可查皆对", "查一不能三读"):
            with self.subTest(item=item):
                result = self.explain(self.source, item)
                self.assertEqual(result.returncode, 0, result.stderr)
                report = json.loads(result.stdout)
                self.assertEqual(report["source"]["sha256_hex"], sha256(self.source.encode()).hexdigest())
                self.assertEqual(report["item"], item)
                self.assertTrue(report["pure_li"])
                self.assertEqual(report["uncited_binders"], [])

    def test_mutations(self):
        for original, changed, reject in [
            # Illicitly promise the other compatible history also had an opportunity.
            ("(箭 (本可查 M W R Q o w) (查清 W R Q (o m) w))",
             "(箭 (本可查 M W R Q o w) (全 ([v : W]) (箭 (本可查 M W R Q o v) "
             "((@ 同 1) R (o m v) (o m w)) ((@ 同 1) 然否 (Q v) (Q w)))))",
             "resolvingGivesLabels"),
            # Let the report certify opportunity alone, ignoring the answer.
            ("(合 (D w) ((@ 同 1) 然否 (Q w) b))",
             "(合 (D w) ((@ 同 1) 然否 b b))", "resolvingGivesLabels"),
            # Query 1 instead of 4 to certify the retained receipt for 4.
            ("假然 (查中知号 假然)", "真然 (查中知号 真然)", "fourRecoverable"),
            # Collide two histories that actually return different records.
            ("四据 四据可查 (失据 真然)", "一据 一据可查 (失据 真然)", "firstLookupCannotReadLabels"),
        ]:
            with self.subTest(change=changed):
                self.assertIn(original, self.source)
                result = self.explain(self.source.replace(original, changed, 1), "查一不能三读")
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(f'decl: Some("{reject}")', result.stderr)
                self.assertIn("TypeMismatch", result.stderr)
