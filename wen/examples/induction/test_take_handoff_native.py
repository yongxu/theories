"""Check the handoff proofs and challenge their quantifier order and stock use."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import unittest

if __package__:
    from .take_replay import HERE, WEN, check, num
else:
    from take_replay import HERE, WEN, check, num


@unittest.skipUnless(Path(WEN).is_file(), "build wen_m0 to check native terms")
class HandoffLaws(unittest.TestCase):
    source = (HERE / "take_handoff.wenz").read_text(encoding="utf-8")

    def explain(self, source, item):
        return subprocess.run(
            [WEN, "explain", "--wenz", HERE / "take.wenz", "--wenz", "/dev/stdin",
             "--item", item, "--json"],
            input=source, text=True, capture_output=True, timeout=30)

    def admitted(self, source, item):
        result = self.explain(source, item)
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(report["source"]["sha256_hex"], sha256(source.encode()).hexdigest())
        self.assertEqual(report["item"], item)
        self.assertTrue(report["pure_li"])
        self.assertEqual(report["uncited_binders"], [])

    def test_general_laws(self):
        for item in ("首票判", "同首故逐可", "从严取首", "共报判", "共报故同首", "共报故逐三"):
            with self.subTest(item=item):
                self.admitted(self.source, item)

    def test_mutations(self):
        for original, changed, reject in [
            ("(合 (P y) ((@ 同 1) A y x))", "(合 (P y) ((@ 同 1) A y y))", "pinnedGivesRest"),
            ("(k (余 A s x))))", "(k s)))", "pinnedGivesRest"),
            ("(领 A (钉 A (P w) x) (s w) (k w))", "(领 A (P w) (s w) (k w))", "firstIffAllRests"),
            ("(箭 (k u t) (k w t))", "(箭 (k w t) (k w t))", "firstFromHardest"),
            ("(逐余 A W s x) (余 A S x)) :=", "(逐余 A W s x) S) :=", "coverAfterDraw"),
            ("(钉 A (Q w) y)", "(钉 A (Q w) x)", "reportGivesIntersection"),
            ("(交堆 A W Q) (交堆 A W R)", "(交堆 A W P) (交堆 A W R)", "reportGivesIntersection"),
            ("(交堆 A W R)) (交堆 A W s)", "(交堆 A W R)) (交堆 A W P)", "reportGivesIntersection"),
        ]:
            with self.subTest(change=changed):
                self.assertIn(original, self.source)
                result = self.explain(self.source.replace(original, changed, 1), "共报判")
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(f'decl: Some("{reject}")', result.stderr)
                self.assertIn("TypeMismatch", result.stderr)

    def test_stock_changes_after_same_reading(self):
        # Everyone qualifies. The two stocks are {0,1,2} and {1,2,3}. A common
        # first ticket exists, as do adaptive completions, but no fixed triple.
        a, b, c, d, n = map(num, range(5))
        first = f"{n} {c} 全有 此堆 后两次"
        triple = f"{n} {c} 全有 全有 全有 此堆"
        full = f"{d} {b} 全有 全有 全有 全有"
        lines = [
            "(子 HANDOFF-STOCK",
            "(出 用 透 全有 (理) ([_ : 数]) : (箭 数 然否) := 数全堆)",
            "(出 用 透 此堆 (理) ([w : 数] [x : 数]) : 然否 :="
            f"  (然反 (数判同 x (数减 {d} (数乘 w {d})))))",
            "(出 用 透 后两次 (理) ([_ : 数]) : 数路 :="
            f"  (数连取 (数取 {n} 数全堆) {c}))",
            check("逐领", f"(数逐可 {first})", True),
            check("可定首", f"(数同首 {first})", True),
            check("首票在", f"(数守首 {first} {b})", True),
            check("首票缺", f"(数守首 {first} {a})", False),
            check("逐三领", f"(数逐三 {triple})", True),
            check("可定三", f"(数共报 {triple})", False),
            check("只合一处", f"(数核报 {triple} {a} {b} {c})", False),
            check("各号在堆", f"(数核报 {full} {a} {b} {c})", True),
            check("重复", f"(数核报 {full} {a} {b} {a})", False),
            check("越界", f"(数核报 {full} {a} {b} {d})", False),
            check("空组", f"(数共报 {d} {a} 全有 全有 全有 全有)", False),
            ")",
        ]
        self.admitted(self.source + "\n".join(lines) + "\n", "空组")
