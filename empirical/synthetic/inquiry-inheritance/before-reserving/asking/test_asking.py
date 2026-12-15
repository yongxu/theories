"""No unseen trial seeds in these tests."""
from dataclasses import astuple
import unittest
import json
import trial
from ask import Plan, Learner, Rule, shape, gap, SCALE
from continuation import (BASE, np, learn, wire, choices, inquiry, from_row, close, end,
                          Purse, old)
from score import load, book, group, SITES
from traceback_letters import older, prefix


class WithinTheLetter(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        records = load(BASE/"ledger.jsonl.gz")
        cls.known = records[256:]
        cls.more = load(BASE/"after.jsonl.gz")[256:]
        cls.policy = book(records[:256], "cash")[0]

    def test_unlabelled_roots_on_two_witnesses(self):
        for i in (1, 15):
            r = self.known[i]
            d = r["B"]["D"]
            sent = wire(r, d["letter"])
            legal = choices(sent)
            self.assertEqual(len(legal), 4)
            self.assertEqual(legal[:2], [sent, wire(r, d["received"])])
            self.assertEqual(older(sent), legal[1])
            self.assertEqual([len(json.loads(w)[1]) for w in legal], [7, 4, 1, 1])
        zero = learn.pack(learn.ZERO)
        self.assertEqual(choices(zero), [zero])
        self.assertIsNone(older(zero))

    def test_old_ledger_and_charged_first_answer(self):
        for i in (0, 1, 3, 4, 12, 15, 53):
            r, extra = self.known[i], self.more[i]
            p, b = from_row(r), r["B"]
            try:
                d = b["D"]
                c = wire(r, d["received"])
                for mode in SITES:
                    for k in "CD":
                        original = b[mode][k]
                        letter = wire(r, original["E"]["received"])
                        def start(slot, y=None):
                            return inquiry(p, d, b["reserve"], mode, c, lambda _: slot,
                                           lambda v: letter, y)
                        for slot in [-1]+[j for j, _ in prefix(b[mode])[:1]]:
                            path = start(slot)
                            e = path["E"].copy()
                            e["received"] = e.pop("selected")
                            self.assertEqual(original["E"], e)
                            self.assertEqual(original["tails"], path["tails"])
                            self.assertEqual(end(p, c, mode, path), extra[mode][k]["read"])
                        with self.assertRaises((ValueError, AssertionError, RuntimeError)):
                            start(-1, 1)
            finally:
                close(p)

    def test_entire_trial_on_previously_exposed_rows(self):
        learn_from = {k: Learner() for k in trial.CHANNELS}
        for i in range(5):
            z = trial.make(self.known[i]["seed"], learn_from, True)
            self.assertEqual(len(z["trial"]["paths"]), 1)
        rules = {k: v.freeze() for k, v in learn_from.items()}
        for i in (0, 1, 3, 4, 12, 15, 53):
            r, h = self.known[i], self.more[i]
            z = trial.make(r["seed"], rules, False)
            for mode in SITES:
                event = z[mode]
                self.assertEqual(set(event["actions"]), set(trial.TAGS))
                for a in "DC":
                    path = event["paths"][event["actions"][a][-1]]
                    self.assertEqual(path["end"], h[mode][a]["read"]["end"])
                    self.assertEqual(path["report"], h[mode][a]["read"]["receipt"])
                    self.assertEqual(path["E"][2], r["B"][mode][a]["E"]["end"])

    def test_no_mixed_wallet(self):
        p = Purse([1000000, 80*1024], "E")
        self.assertFalse(old.Allowance(p, 1, 160).can(2))
        self.assertEqual(p.cash[1], 81920)


class Questions(unittest.TestCase):
    def test_sign_alone_cannot_name_an_action(self):
        with self.assertRaises(ValueError):
            Plan(2, 0, 1).choose(None)
        with self.assertRaises(ValueError):
            Plan(-1, 0, 1).choose(1)
        with self.assertRaises(ValueError):
            Learner().record(np.eye(4), 0, None, 1, 42)

    def test_reverse_the_history(self):
        f = np.array([[1., 1., 1., .7], [1., 1., 0., .5]])
        table = np.array([[.5, .5], [.9, -.9], [-.2, .2]])
        self.assertEqual(gap(f, table), Plan(1, 1, 0))
        self.assertEqual(Learner().freeze().predict(f, table)["full"], Plan(-1, 0, 0))
        for reverse in (1, -1):
            m = Learner()
            for _ in range(24):
                for y in (-1, 1):
                    for k in (0, 1):
                        m.record(f, k, table[1], y, int(y*reverse*(1-2*k)*SCALE))
            v = m.freeze().predict(f, table)
            self.assertEqual(astuple(v["full"]), (1, int(reverse == 1), int(reverse == -1)))
            self.assertEqual(v["late"].minus, v["late"].plus)
            self.assertEqual(v["late"].slot, v["full"].slot)

    def test_message_codes(self):
        for income in (None, -4, 0, 42):
            z = {"report": income, "H": [0, -8, "reverse"]}
            self.assertEqual(trial.receipts(z)["H"], None if income is None else -8)
            self.assertEqual(trial.receipts(z)["arrived"], None if income is None else SCALE)
            self.assertEqual(trial.receipts(dict(z, H=None))["H"],
                             None if income is None else 0)


if __name__ == "__main__":
    unittest.main()
