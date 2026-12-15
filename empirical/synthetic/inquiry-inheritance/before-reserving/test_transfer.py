"""Only hand examples and already published discovery cases."""
from itertools import product
import gzip
import json
import unittest

import study
from study import np, S, DUE, Notebook
import score
import challenge
from trace import shortest_flips, paid, loss, ROOM


class TestTransfer(unittest.TestCase):
    def test_ties_do_not_recover_a_lost_option(self):
        xs = [[1.0]*40]*16
        for signs in ([1]*16, [-1]*16, [1, -1]*8):
            self.assertEqual(study.old.heir.review(b"[1,[[4,0]]]", xs, signs),
                             (b"[1,[[4,0]]]", "keep"))

    def test_minimal_changes(self):
        # Includes a half-tick tie and negative action.
        acts = np.array([-32, 200, -11, 11])
        vectors = list(map(np.array, product((1, -1), repeat=len(acts))))
        for acts in (acts, np.array([0, 32, 0, 0])):
            for base in (DUE, DUE+2, DUE+32, DUE+300):
                for signs in vectors:
                    total = base+paid(acts, signs)
                    if total < DUE:
                        continue
                    flips = shortest_flips(acts, signs, total)
                    optimum = min((np.count_nonzero(s != signs) for s in vectors
                                   if base+paid(acts, s) < DUE), default=None)
                    self.assertEqual(len(flips) if flips else None, optimum)
            self.assertEqual(max(-paid(acts, s) for s in vectors), loss(acts))

    def test_payment_cannot_take_from_other_wallet(self):
        def post(one):
            return study.return_bill([dict(end=[one, 100*S], bills=[["income", -123]])])
        self.assertIsNone(study.return_bill([]))
        self.assertIsNone(post(16*S-1)["receipt"])
        self.assertEqual(post(16*S)["receipt"], -123)
        self.assertEqual(post(16*S)["end"], [0, 84*S])

    def test_only_earlier_paid_reply(self):
        b = Notebook()
        b.record(0, "new", "C", 2)
        self.assertEqual(b.send(0, "new"), "D")
        b.record(0, "new", "D", 1)
        self.assertEqual(b.send(0, "new"), "C")
        self.assertEqual(b.send(1, "new"), "D")
        self.assertEqual(b.send(0, "other"), "D")
        b.record(0, "new", "C", None)
        self.assertEqual(b.send(0, "new"), "D")
        with self.assertRaises(ValueError):
            b.record(0, "new", "C", {"oracle": True})

    def test_train_does_not_receive_shadow_receipt(self):
        books = study.booklets()
        t = {"return": {"receipt": 3}, "copy": {"return": {"receipt": -4}}}
        row = {"assigned": (1, "D"), "B": {"D": {"action": "new"}, "actual": t}}
        study.update(books, row)
        self.assertEqual(books["cash"].estimate(1, "new", "D"), 3)
        self.assertEqual(books["copy"].estimate(1, "new", "D"), -4)
        self.assertIsNone(books["cash"].estimate(1, "new", "C"))

    def test_actual_choice_controls_and_scope(self):
        with gzip.open(ROOM/"ledger.jsonl.gz") as stream:
            old = {r["seed"]: r for r in map(json.loads, stream)
                   if r["seed"] in (1266329, 1266335)}
        programs = {k: Notebook().policy() for k in score.LEARNED}
        r = study.Project(1266329, policies=programs).panel()
        for arm in ("cover", "extra"):
            baseline = score.grade.route(old[1266329], "split", arm)
            z = score.result(r, arm)
            self.assertEqual(z["end"], baseline["steps"][2]["end"])
            self.assertEqual(z["later"], score.gpass(baseline))
            self.assertEqual(z["G"], score.first.q(baseline["tails"], 0))
        self.assertEqual(score.timing([r])["witness"], [1266329])
        self.assertEqual([min(r["A"][k]["F"]["end"]) for k in ("fixed", "late", "live")],
                         [52677, 52035, 86509])
        x = old[1266335]
        rep = challenge.Replay(x, challenge.Counter())
        alt = challenge.fork(rep, [score.grade.route(x, "split", k) for k in ("cover", "extra")])
        self.assertEqual(alt["edge"], (25351, 24839))
        self.assertEqual(alt["actual"], 25351)
        self.assertEqual(alt["actualWin"], [True, False])

    def test_support_and_denominator(self):
        rows = [dict(seed=i, part="train" if i in study.TRAIN else "test")
                for i in (*study.TRAIN, *study.TEST)]
        z = score.summarize(rows)
        self.assertEqual(z["entered"], [0, 0])
        self.assertFalse(any(z["verdict"].values()))
        with self.assertRaises(ValueError):
            score.summarize(rows[:-1])


if __name__ == "__main__":
    unittest.main()
