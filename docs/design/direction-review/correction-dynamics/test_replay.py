"""Focused regression tests, including the observations that separate mechanisms."""
from copy import deepcopy
import unittest

from ledger import FOUR, MODES, TEST, WORK, branch, cases, earlier, employment, histories, pay
from replay import VIEWS, before, evaluate, frontier, reserved, solve, target


class Replay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.old = list(cases())
        cls.new = list(cases("lower"))
        cls.lookup = {(r.seed, r.rep, r.phase): r for r in cls.old}
        cls.orig = {(old["seed"], old["rep"]): (earlier(src), old["gates"], h, a)
                    for src, old, h, a in histories() if old["seed"] in FOUR}

    def test_counts(self):
        self.assertEqual(len(self.lookup), 504)
        self.assertEqual(sum(r.rep == 0 and r.routes["held"].proposal == "closed"
                             for r in self.old), 70)
        first, four = {}, {}
        for name, goal, s, _ in evaluate(self.old, extra=True):
            (first if name == "first" else four)[goal] = s
        self.assertEqual(first["all"]["targets"], [241, 7, 7, 1])
        self.assertEqual(first["G"]["targets"], [241, 15, 0, 0])
        for s in first.values():
            self.assertFalse(any(s["misses"].values()))
        self.assertEqual(four["G"]["targets"], [40, 216, 0, 0])
        self.assertEqual(four["all"]["targets"], [40, 75, 113, 28])
        self.assertEqual([four[k]["floor"] for k in ("G", "all")], [3, 14])
        self.assertEqual(list(four["G"]["misses"].values()), [10, 4, 4, 4, 3, 4, 4, 4, 4])
        self.assertEqual(list(four["all"]["misses"].values()), [22, 16, 16, 16, 14, 16, 16, 16, 16])

    def test_same_tree_for_both_goals(self):
        for view in VIEWS:
            original = {"fixed": [(10, 35), (21, 22)], "cash": [(3, 27), (14, 14)]}
            self.assertEqual(frontier(self.old, view), original.get(view, [(4, 29), (15, 16)]))
        self.assertEqual(frontier(self.new, "proposal"), [(4, 28), (15, 15)])

    def test_cannot_wait_for_full_information(self):
        for seed, keys, expect in (
                (1268346, [(0, 1), (19, 0)], [(1, 0), (1, 3)]),
                (1268378, [(0, 0), (20, 0)], [(0, 2), (1, 0)])):
            records = [self.lookup[seed, *key] for key in keys]
            self.assertEqual([tuple(max(r.routes[w].levels.values()) for w in WORK)
                              for r in records], expect)
        _, _, h, a = self.orig[1268346, 0]
        for row, scale, enough in ((h, 232, True), (a, 155, False)):
            g = row["unspent"]["tails"][1]
            u = g["use"]
            self.assertEqual((g["action"], u["newSplit"], u["c"]), ("reverse", 126, scale))
            self.assertEqual(u["quality"] > u["ceiling"]+.05, enough)

    def test_which_wallet(self):
        prior, _, _, a = self.orig[1268346, 19]
        d = prior[0]
        ignored = a["parties"][1]["ignore"]["tails"][0]
        self.assertEqual(ignored["end"], [241832, 259068])
        self.assertGreaterEqual(min(ignored["end"]), min(d))
        self.assertEqual(d[1]-ignored["end"][1], 14840)
        self.assertEqual(a["parties"][1]["reopen"]["later"][-1]["end"], [154919, 172155])

    def test_conflict_before_paying(self):
        x, y = (self.lookup[1268361, rep, 1] for rep in (6, 11))
        for w in WORK:
            a, b = x.routes[w], y.routes[w]
            self.assertEqual(before("combined", a), before("combined", b))
            self.assertEqual(a.readings, b.readings)
            self.assertEqual(a.proposal, "retire")
            self.assertEqual(a.readings["left"], "reverse")
            self.assertEqual(a.readings["right"], "reverse")
            for r, who in ((a, "right"), (b, "left")):
                self.assertEqual([k for k, v in r.levels.items() if v >= 1], [(who, "reopen")])
            self.assertEqual(solve([(a, 2), (b, 2)], "opinion")[0], 1)

    def test_delayed_reserve(self):
        changes = reserved(self.new)
        self.assertEqual(set(changes), {"matched", "gained"})
        self.assertEqual(len(changes["matched"]), 97)
        self.assertEqual(len({tuple(v[:2]) for v in changes["matched"]}), 68)
        self.assertEqual(changes["gained"], [[1268378, "11/keep", "advance", 2, 3]])
        for x, y in zip(self.old, self.new, strict=True):
            self.assertEqual(target(x, 3), target(y, 3))
            for w in WORK:
                self.assertEqual({k: v for k, v in y.routes[w].levels.items() if k[0] != "reserve"},
                                 x.routes[w].levels)
        for name, goal, s, _ in evaluate(self.new):
            if name == "four" and goal == "all":
                self.assertEqual(list(s["misses"].values()), [21, 15, 15, 15, 14])
        for rep in (11, 26):
            r = self.lookup[1268378, rep, 0].routes["advance"]
            self.assertEqual(r.levels["none", ""], 2 if rep == 11 else 3)
            self.assertEqual([r.levels["right", m] for m in MODES], [3 if rep == 11 else 1]*3)
        _, _, _, a = self.orig[1268378, 11]
        f, p = a["unspent"], a["parties"][1]["ignore"]
        self.assertEqual(f["tails"][0]["use"], p["tails"][0]["use"] | {"r": f["tails"][0]["use"]["r"]})
        h, other = f["later"][0], p["later"][0]
        self.assertEqual(h["letter"], other["letter"])
        self.assertEqual(h["start"][1]-TEST, other["start"][1])
        self.assertEqual([s["use"]["c"] for s in (h, other)], [1024, 993])

    def test_refuse_spliced_traces(self):
        with self.assertRaisesRegex(ValueError, "earlier default"):
            pay([10, 10], [(-11, 0), (15, 0)])
        prior, gates, _, original = self.orig[1268346, 19]
        a = deepcopy(original)
        a["held"][1] = 0
        with self.assertRaisesRegex(ValueError, "registration"):
            employment(prior, a, "advance")
        a = deepcopy(original)
        a["parties"][1]["reopen"]["later"][0]["received"] = a["unspent"]["tails"][0]["letter"]
        with self.assertRaisesRegex(ValueError, "incoming letter"):
            branch(prior, gates, a, a["end"], 0)
        a = deepcopy(original)
        a["parties"][1]["reopen"]["tails"][0]["personal"]["amount"] -= 1
        with self.assertRaisesRegex(ValueError, "changed evidence"):
            branch(prior, gates, a, a["end"], 0)


if __name__ == "__main__":
    unittest.main()
