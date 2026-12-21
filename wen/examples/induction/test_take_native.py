"""Change the definitions under the original proofs, not the printed verdicts."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import unittest

if __package__:
    from .take_replay import WEN
else:
    from take_replay import WEN


class FiniteLists(unittest.TestCase):
    def test_ticket_sharing(self):
        root = Path(__file__).resolve().parents[3]
        proof = root / "wen/proofs/TicketSharing.lean"
        result = subprocess.run(
            [os.environ.get("WEN_LEAN", "lean"), "-j1", "-DwarningAsError=true", proof],
            cwd=root / "formal", capture_output=True, text=True, timeout=90)
        log = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, log)
        for name in ("shared_iff_conflict", "shared_iff_bounded", "one_vs_two"):
            self.assertIn(f"'TicketSharing.{name}' does not depend on any axioms", log)


@unittest.skipUnless(Path(WEN).is_file(), "build wen_m0 to check native terms")
class TakeLaws(unittest.TestCase):
    source = Path(__file__).with_name("take.wenz").read_text(encoding="utf-8")

    def explain(self, source, item="同票判"):
        return subprocess.run(
            [WEN, "explain", "--wenz", "/dev/stdin", "--item", item, "--json"],
            input=source, text=True, capture_output=True, timeout=30)

    def test_native_laws(self):
        for item in ("循领得配", "依配可领", "同票判"):
            with self.subTest(item=item):
                result = self.explain(self.source, item)
                self.assertEqual(result.returncode, 0, result.stderr)
                report = json.loads(result.stdout)
                self.assertEqual(report["source"]["sha256_hex"], sha256(self.source.encode()).hexdigest())
                self.assertTrue(report["pure_li"])
                self.assertEqual(report["item"], item)
                self.assertEqual(report["uncited_binders"], [])

    def test_mutations(self):
        for original, changed, reject in [
            ("(C (C (s x) (P x))", "(C (C (s x) (s x))", "drawIntro"),
            ("(k (扣 A V C D s x))", "(k s)", "drawIntro"),
            ("(g t k)", "(g s k)", "drawsGiveAllocation"),
            ("f (数继 i) g (数继 j)", "f (数继 i) g (数继 i)", "sharingGivesOverlap"),
            ("(同票见合 A P Q s dq)", "(同票见合 A P Q s dp)", "sharingIffOverlap"),
            ("(d (f i))", "(d (f 数零))", "scanPrefix"),
            ("[bq : (不能再 A Q", "[bq : (不能再 A P", "overlapGivesSharing"),
        ]:
            with self.subTest(change=changed):
                self.assertIn(original, self.source)
                result = self.explain(self.source.replace(original, changed, 1))
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(f'decl: Some("{reject}")', result.stderr)
                self.assertIn("TypeMismatch", result.stderr)
