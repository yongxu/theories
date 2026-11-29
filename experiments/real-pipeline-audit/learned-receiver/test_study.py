"""AI-written. Small boundary regressions using constructed inputs only."""
import json
from pathlib import Path
import sqlite3
import tempfile
import unittest

from policies import choose, learned
from run import endpoint


class ReceiverStudy(unittest.TestCase):
    def test_historical_support(self):
        snapshot = json.loads(Path(__file__).with_name("snapshot.json").read_text())
        for key, historical in snapshot["actions"].items():
            self.assertEqual(learned(snapshot["weights"], list(map(int, key))), historical)

    def test_equal_access_rules(self):
        for proposal in range(2):
            own = [int(i == proposal) for i in range(2)]
            for arm in ("keyed", "deficit", "threshold"):
                self.assertEqual(choose(arm, proposal, [1, 1], own, 2), 1 - proposal)
                self.assertEqual(choose(arm, proposal, [1, 1], [1, 1], 2), 2)
            self.assertEqual(choose("after_commit", proposal, [1, 1], own, 2), proposal)

    def test_held_receipt_and_closed_route(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "local.db"
            with endpoint(path) as call:
                call("prefix", 1, [[[0, "1/prefix/0"], [1, "1/prefix/1"]], [1, 0], [0, 1]])
                self.assertEqual(call("read", 1)[0], [0, 0])
                call("close", 1, [[1, "1/final/1"]])
            with sqlite3.connect(path) as db:
                self.assertEqual(db.execute("SELECT client FROM ack ORDER BY client").fetchall(), [(0,), (1,)])
                self.assertEqual(db.execute("SELECT stage,client FROM delivery ORDER BY client").fetchall(),
                                 [("prefix", 0), ("final", 1)])
                self.assertEqual(db.execute("SELECT payload_bits FROM read_log").fetchall(), [(2,)])


if __name__ == "__main__":
    unittest.main()
