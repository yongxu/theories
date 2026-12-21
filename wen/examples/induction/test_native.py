import json
import os
from pathlib import Path
import subprocess
import unittest

if __package__:
    from .discover import fit, mirror_reply
    from .learn import Conflict, Inquiry
    from .discover import tickets
    from .native import emit, emit_choices
    from .test_learn import snapshot
else:
    from discover import fit, mirror_reply
    from learn import Conflict, Inquiry
    from discover import tickets
    from native import emit, emit_choices
    from test_learn import snapshot


class Render(unittest.TestCase):
    def test_choices(self):
        self.assertEqual(emit_choices(2, ((3,),)), emit(2, (3,)))
        self.assertIn(":=\n  空)", emit_choices(2, ()))
        self.assertIn(":=\n  真)", emit(2, ()))
        alternatives = emit_choices(3, ((3,), (5,), (6,)))
        self.assertIn("(分命 ((@ 有 1) A (函 ([x : A]) (合 (P0 x) (P1 x)))) (分命 ", alternatives)
        self.assertNotIn("各有", alternatives)

    def test_invalid_masks(self):
        for masks in [(0,), (4,), (1, 1), (2, 1), (1, 3)]:
            with self.assertRaises(ValueError):
                emit(2, masks)


# Equality can witness the first pair at true and the last slot at false.
# Exchanging the last two slots would require true and false to coincide.
USE = """
(子 CHECK|"复用"|"Reuse"
(出 律 藏 可用|use (理) () : (联用 然否 然否 ((@ 同 1) 然否) 真然 真然 假然) :=
  (若 [P : (箭 然否 理境) := (函 ([x : 然否]) (合 ((@ 同 1) 然否 真然 x) ((@ 同 1) 然否 真然 x)))]
    (若 [Q : (箭 然否 理境) := (函 ([x : 然否]) ((@ 同 1) 然否 假然 x))]
      (若 [t : ((@ 同 1) 然否 真然 真然) := ((@ 同反 1) 然否 真然)]
        (合立 ((@ 有 1) 然否 P) ((@ 有 1) 然否 Q)
          ((@ 有立 1) 然否 P 真然 (合立 ((@ 同 1) 然否 真然 真然) ((@ 同 1) 然否 真然 真然) t t))
          ((@ 有立 1) 然否 Q 假然 ((@ 同反 1) 然否 假然)))))))
)
"""

WEN = os.environ.get("WEN_M0", Path(__file__).resolve().parents[2] / "target/debug/wen_m0")


@unittest.skipUnless("WEN_M0" in os.environ or Path(WEN).is_file(), "wen_m0 unavailable")
class Kernel(unittest.TestCase):
    def check(self, source, item, reject=None):
        result = subprocess.run(
            [WEN, "explain", "--wenz", "/dev/stdin", "--item", item, "--json"],
            input=source, text=True, capture_output=True, timeout=30,
        )
        if reject:
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn(f'decl: Some("{reject}")', result.stderr)
            self.assertIn("TypeMismatch", result.stderr)
            return
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads(result.stdout)
        self.assertTrue(report["pure_li"])
        return report

    def test_overlap_and_unused(self):
        source = emit(4, (3, 6))
        self.assertEqual(self.check(source, "新字")["unused_binders"], [4])
        self.check(source, "各有")
        self.check(source.replace("合右 (P0 x)", "合左 (P0 x)"), "各有", reject="eachExists")

    def test_reuse(self):
        data = snapshot("adapter", "before")
        data["rows"] = data["rows"][:3]
        source = emit_choices(3, fit(Inquiry(3), mirror_reply(data)).word())
        self.check(source + USE, "可用")
        swapped = source.replace("(R b1) (R b2)", "(R b2) (R b1)")
        self.check(swapped + USE, "可用", reject="use")

    def test_ticket_repair(self):
        trial = fit(Inquiry(3), tickets)
        with self.assertRaises(Conflict):
            trial.hear((7,), tickets((7,)))
        source = emit_choices(3, fit(trial.reopen(), tickets).word())
        for a, b in [(0, 1), (1, 2), (0, 2)]:
            self.assertIn(f"(非 ((@ 同 1) A x{a} x{b}))", source)
        self.check(source, "联用")

    def test_transfer_between_tables(self):
        prior = fit(Inquiry(2), mirror_reply(snapshot("rehearsal", "before"))).word()
        later = fit(Inquiry(4), mirror_reply(snapshot("adapter", "before"))).word()
        source = emit_choices(4, later, earlier=(2, prior))
        calls = "(合 (旧字 A P0 P1) (旧字 A P2 P3))"
        self.assertIn(calls, source)
        self.check(source, "再用展开")
        self.check(source.replace(calls, calls.replace("P2", "P1")), "再用展开",
                   reject="expandFactored")

    def test_choices(self):
        for choices in [(), ((),), ((3,), (5,))]:
            self.check(emit_choices(3, choices), "联用")


if __name__ == "__main__":
    unittest.main()
