"""Focused checks for the retrospective paired accounting, including a damaged trace."""
import unittest

from cost_of_reply import ARMS, paired, report


class ReplyCostTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = report()

    def test_shared_and_displaced_reviews(self):
        both = self.data["both"]
        for phase, values in (
            ("start", (8718, 0, 0, 0, 0, 0)),
            ("middle", (10092, 1282, 854, 0, 0, 428)),
            ("end", (7318, 1023, 572, 2758, 1204, -753)),
            ("all", (26128, 2305, 1426, 2758, 1204, -325)),
        ):
            keys = ("measured", "gain", "loss", "empty", "rotate_only_hits", "net")
            self.assertEqual(tuple(both[phase][k] for k in keys), values)
        self.assertEqual(both["prefix_net"][-3:], [230, -28, -325])
        self.assertEqual([self.data[s]["all"]["net"] for s in "PO"], [348, -673])

    def test_end_rates_totals_and_controls(self):
        for seed, net in enumerate((-168, -179, -62, 44, -188, -200), start=615101):
            row = self.data[str(seed)]["end"]
            self.assertGreater(row["live"] * row["rotate_measured"], row["rotate"] * row["measured"])
            self.assertEqual(row["net"], net)
            self.assertEqual(row["live"] - row["late"], row["gain"] - row["loss"])
            self.assertEqual(row["live"] - row["shuffle"], row["shuffle_gain"] - row["shuffle_loss"])

    def test_reject_unfunded_label_with_money_left(self):
        # Perfect reach. Fifteen reviews plus fifteen replies exhaust the 30 units.
        paid = ["0" * 23, "5" * 15 + "2" * 8, "0" * 15 + "-" * 8, "-" * 23]
        free = ["0" * 23, "3" * 23, "0" * 23, "-" * 23]
        arms = {k: {"P": free if k in ("rotate", "first") else paid} for k in ARMS}
        rows = list(paired(arms, "P"))
        self.assertEqual(sum(r["empty"] for r in rows), 8)
        self.assertEqual(sum(r["rotate_only_hits"] for r in rows), 0)
        paid[1], paid[2] = "5" * 14 + "2" * 9, "0" * 14 + "-" * 9
        with self.assertRaisesRegex(ValueError, "reply fee"):
            list(paired(arms, "P"))


if __name__ == "__main__":
    unittest.main()
