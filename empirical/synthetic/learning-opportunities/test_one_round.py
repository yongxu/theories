"""Run with verify.py --replies to use the archived training plan."""
import unittest

from one_round import report


class OneRoundTests(unittest.TestCase):
    def test_replay(self):
        rows = report()
        for site, totals, change in (
                ("P", (5791, 5235, 4887, 5317, 4252), (14, 101, 643)),
                ("O", (7435, 6752, 7425, 7423, 7405), (258, 262, 687))):
            a = rows[site]["all"]
            self.assertEqual(tuple(a[k] for k in ("once", "live", "rotate", "stop", "shuffled")), totals)
            self.assertEqual(tuple(a[k] for k in ("gain", "loss", "extra")), change)
            self.assertEqual((a["measured"], a["postage"], a["recovered"]), (14443, 4359, 1379))
        for row in rows.values():
            a = row["all"]
            self.assertEqual(a["once"] - a["live"], a["gain"] - a["loss"] + a["extra"])
        o = [rows[f"{s}/O"]["all"] for s in range(615101, 615107)]
        self.assertEqual([a["once"] - a["rotate"] for a in o], [-25, 19, -16, 28, -23, 27])
