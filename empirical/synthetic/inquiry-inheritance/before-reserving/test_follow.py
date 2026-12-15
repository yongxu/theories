"""Checks on the already frozen records, including crossed and lost reports."""
from copy import deepcopy
from fractions import Fraction
import json
import math
from pathlib import Path
import unittest

import repeat
import measure
import score
import after
import after_score
import silence
import same_receipt

HERE = Path(__file__).resolve().parent


class TestFollow(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = score.load(HERE/"ledger.jsonl.gz")
        cls.data = score.load(HERE/"after.jsonl.gz")
        cls.replicate = score.load(HERE/"repeat.jsonl.gz")

    def test_replay_and_assignment(self):
        rows = self.replicate
        rng = repeat.np.random.default_rng([20261215, 73])
        assignments = [[int(i), "DC"[a]] for i, a in rng.integers(2, size=(4096, 2))]
        self.assertEqual([r["assigned"] for r in rows[:4096]], assignments)
        locked = measure.learn(rows[:4096])
        # Spread checks over both cohorts. Include both nonentrants.
        indices = set(range(0, len(rows), 257)) | {4095, 4096, len(rows)-1}
        indices.update(i for i, r in enumerate(rows) if not r["paths"])
        for i in sorted(indices):
            r = rows[i]
            self.assertEqual(repeat.generate(r["seed"], r["assigned"], locked), r)
        self.assertEqual(measure.measure(score.load(HERE/"paired.jsonl.gz"), True),
                         json.loads((HERE/"paired.json").read_text()))
        self.assertRaises(ValueError, measure.validate, rows[:-1], False)

    def test_no_shadow_learning(self):
        rows = self.replicate[:4096]
        actual = measure.learn(rows)
        # Only recompute; do not modify the saved rows.
        changed = deepcopy(rows)
        for r in changed:
            if r["paths"] and r["group"] == "new":
                s, a = r["assigned"]
                z = r["paths"][str(s)]
                z["C" if a == "D" else "D"]["received"] = -(10**12)
                z[a]["copy"]["received"] = 10**12
                z[a]["q"] = -1
        self.assertEqual(measure.learn(changed), actual)

    def test_policy_scores_from_direct_pairs(self):
        z = measure.measure(self.replicate)
        self.assertEqual(z, json.loads((HERE/"repeat.json").read_text()))
        test = self.replicate[4096:]
        for name, rule in z["policies"].items():
            observed = []
            for row in test:
                for s in "01":
                    if row["paths"]:
                        choice = rule[s+"/"+row["group"]]
                        observed.append(row["paths"][s][choice]["q"])
                    else:
                        observed.append(0.)
            self.assertAlmostEqual(math.fsum(observed)/(2*len(test)), z["quality"][name], 14)

    def test_reject_changing_a_postage_bill(self):
        row, block = self.source[301], deepcopy(self.data[301])
        self.assertEqual(row["seed"], 1276146)
        p, e = row["B"]["split"]["C"], block["split"]["C"]
        after_score.audit_order(p, e)
        e["read"]["receipt"] += 1
        self.assertRaises(ValueError, after_score.audit_order, p, e)
        self.assertEqual(after.post([16*1024, 18*1024], 0), ([0, 2048], 0))
        self.assertIsNone(after.post([16*1024-1, 18*1024], 0)[1])

    def test_charge_and_order(self):
        z = after_score.summarize(self.source, self.data)
        self.assertEqual(z, json.loads((HERE/"after.json").read_text()))
        for i in (8, 256, 257, 301):
            self.assertEqual(next(after.generate([self.source[i]])), self.data[i])
        a = self.data[301]["split"]["C"]
        self.assertFalse(score.gpass(a["post"]))
        self.assertTrue(score.gpass(a["read"]))
        x, y = [a[k]["tails"][0] for k in ("post", "read")]
        self.assertEqual(x["signs"], y["signs"])
        self.assertEqual(y["use"]["r"]-x["use"]["r"], 16*1024)
        worst = round(Fraction(y["use"]["loss"], 2048))
        self.assertEqual(worst-x["use"]["r"], 16308)

    def test_same_input_to_sender(self):
        stats = silence.replay()
        self.assertEqual(stats["training"]["tally"]["lost"]["n"], 56)
        self.assertEqual(stats["training"]["tally"]["lost"]["G/negative"], 0)
        self.assertEqual(stats["prefix"]["differences"], [])
        effects = same_receipt.run(self.source, self.data)
        w = effects["witnesses"][0]
        self.assertEqual((w["seed"], w["report"], w["newReportChoices"]),
                         (1276154, 22655, [15837, 0]))
        observed, reversed_sign = [effects["twoLetters"][s] for s in ("-1", "1")]
        for z in (observed, reversed_sign):
            self.assertEqual([z[k]["original"] for k in "CD"], [22655, 0])
        self.assertEqual([z["C"]["passH"]-z["D"]["passH"] for z in
                          (observed, reversed_sign)], [1, 0])
        self.assertEqual([z["C"]["instead"]-z["D"]["instead"] for z in
                          (observed, reversed_sign)], [15837, 0])
        self.assertTrue(all(not v["notExcluded"] for v in effects["ceilings"].values()))


if __name__ == "__main__":
    unittest.main()
