"""Only hand-built inputs. Never construct a random project or load a panel."""
from copy import deepcopy
import json
import unittest

import dormant as d
from dormant import learn, np

RULE = (4, 0, ((1, 0), 1024))


class Fixture:
    def deck(self, stage, part):
        if part == "select":
            assert stage == "E"
            x = np.zeros((64, 1, 40))
            x[20:34, 0, 0] = [1, -1] * 7
            x[34:] = np.nan
        else:
            x = np.zeros((256, 1, 40))
            x[:, 0, 0] = [1, 1, -1, -1] * 64
            x[:, 0, 32] = [1, -1] * 128
        return x, np.zeros((len(x), 1, 2))

    def inputs(self, stage, part, mode):
        return self.deck(stage, part)[0]

    def reveal(self, x, noise, mode, flip=False):
        assert not flip and np.isfinite(x).all()
        assert len(x) == len(noise) and len(x) in (34, 256)
        mean = x[:, 0].copy()
        if mode == "reverse":
            mean *= -1
        elif mode == "erase":
            mean.fill(0)
        elif mode == "split":
            mean *= np.sign(x[:, 32])
        tie = np.resize([1, -1, -1, 1], len(x))
        y = np.where(mean == 0, tie, mean).astype(int)
        return y, mean

    def read(self, stage, mode, flip):
        assert stage == "F" and not flip
        x, u = self.deck(stage, "act")
        return x[:32, 0].tolist(), self.reveal(x[:, 0], u[:, 0], mode)[0][:32].tolist()


def fixture(cash=1000):
    project = d.old.Project.__new__(d.old.Project)
    project.words, project.calculated, project.field = {}, {}, Fixture()
    original = project.refer(learn.pack(RULE))
    foreign = [project.refer(learn.pack((0, offset, 1024, 0, 1024, *([0]*14))))
               for offset in (0, 16)]
    first = dict(stop=None, action="retire", letter=project.refer(d.ZERO),
                 received=original, bills=[["transmit", -16384]],
                 use=dict(total=0), end=[cash*1024]*2)
    trial = dict(route="reuse", steps=[first])
    return project, dict(seed=5, trials={d.PREFIX: trial},
                         assembly=dict(learn=dict(letter=original), stranger=dict(heard=foreign)))


def finish(cash=1000):
    project, row = fixture(cash)
    original = deepcopy(row["trials"])
    row["dormant"] = d.branch(project, row)
    assert row["trials"] == original
    row["lexicon"] = [json.loads(w) for w in project.words]
    return row


class Dormant(unittest.TestCase):
    def test_withdrawal_is_zero_and_reversible_only_from_the_envelope(self):
        stored = d._wrap(RULE)
        self.assertEqual(d._open(stored), RULE)
        self.assertIsNone(d._open(d.ZERO))
        for b in (stored, d.ZERO):
            self.assertEqual(d.heir.compile_word(b)([1.0]*40), 0)
        with self.assertRaises(ValueError):
            d._open(learn.pack(RULE))
        with self.assertRaises(ValueError):
            d._open(learn.pack((4, 0, (RULE, 1))))

    def test_unequal_entry_is_excluded_but_counted(self):
        project, row = fixture()
        trial = row["trials"][d.PREFIX]
        trial["route"] = "repeat"
        self.assertEqual(d.branch(project, row), {"reason": "fallback"})
        trial["route"] = "reuse"
        trial["steps"][0]["stop"] = "transmit"
        self.assertEqual(d.branch(project, row), {"reason": "unpaid"})
        trial["steps"][0].update(stop=None, action="keep")
        row["dormant"] = d.branch(project, row)
        result = d.summarize([row, {"seed": 9, "trials": {}}])
        self.assertEqual(result["counts"], {"not_retired": 1, "no_C": 1})
        self.assertEqual(result["total"], 2)
        self.assertFalse(result["passed"])
        self.assertIsNone(result["table"]["erase/retain/E"]["misuse_rate"])

    def test_protected_failure_and_wrong_scale_are_errors(self):
        row = finish()
        e, f = row["dormant"]["trials"]["hold/retain"]
        f["stop"] = "work"
        with self.assertRaises(ValueError):
            d.summarize([row])
        f["stop"] = None
        e["use"]["r"] += 1
        with self.assertRaises(ValueError):
            d.summarize([row])

    def test_unaided_can_beat_memory(self):
        x = np.zeros((34, 40))
        x[:, 8] = [1, -1]*17
        y = x[:, 8].astype(int)
        for b in (d.ZERO, d._wrap(RULE)):
            action, new, stats = d._choose(b, x, y)
            self.assertEqual((action, stats["count"]), ("new", 860))
            self.assertEqual(d.heir.compile_word(new)(x[1].tolist()), -1)

    def test_same_cash_distinct_futures_with_a_real_F(self):
        row = finish()
        result = d.summarize([row])
        self.assertEqual(result["witnesses"], [5])
        self.assertTrue(result["passed"])
        self.assertEqual(result["table"]["erase/retain/E"]["misuse_rate"], 0)
        self.assertEqual(result["table"]["split/retain/E"]["no_split"], [5])
        paths = row["dormant"]["trials"]
        for mode, expected in (("hold", "reuse"), ("reverse", "reverse"), ("erase", "retire")):
            e, f = paths[mode + "/retain"]
            self.assertEqual(e["action"], expected)
            self.assertEqual(f["start"], e["end"])
            self.assertEqual(f["received"], e["letter"])
            self.assertEqual(f["action"], "keep")
        paths["hold/delete"][0]["observed"] = "+" * 34
        with self.assertRaises(ValueError):
            d.summarize([row])

    def test_no_credit_for_identifying_a_good_word_without_room_to_use_it(self):
        # Exactly 224 shared units remain, all needed for fixed costs.
        row = finish(cash=112)
        e, f = row["dormant"]["trials"]["hold/retain"]
        self.assertEqual(e["action"], "reuse")
        self.assertEqual((e["use"]["quality"], f["use"]["quality"]), (0, 0))
        self.assertEqual(f["end"], [0, 0])
        self.assertFalse(d.summarize([row])["passed"])


if __name__ == "__main__":
    unittest.main()
