"""AI-written handcrafted journal receipts for the path auditor. No worker runs."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from check_paths import AuditError, check_forced_path
from workloads import jobs


def inspected_b():
    bootstrap, pending, fresh = jobs("fifo_pair", 2)
    effects = []
    for item in [bootstrap, *pending, *fresh]:
        prior = item is bootstrap
        effects.append({
            "id": item["id"], "klass": item["klass"], "payload": item["payload"],
            "tick": 0 if prior else 2, "worker": 101 if prior else 103,
        })
    return {
        "backend": "journal", "family": "fifo_pair", "world": "b", "repair": "preserve",
        "budget": 2, "variant": "standard", "grant_b": True,
        "bootstrap": bootstrap, "pending": pending, "fresh": fresh,
        "old_pid": 101, "new_pid": 103, "old_exit": 0, "new_exit": 0, "retired_before_new": True,
        "old": {"repaired": True, "credits_left": 1, "completed": 1,
                "ordinary_delivered": 0, "blocked_before": 1},
        "public": {"witness": True, "grant_b": True, "budget": 2},
        "choice": "b", "query": {"tick": 1, "receipt": "b"},
        "applied": {"tick": 2, "executed": ["b"], "backlog": 0}, "effects": effects,
    }


class PathAuditTests(unittest.TestCase):
    def test_reachable_unpriced_receipt_even_when_this_forced_route_succeeds(self):
        row = inspected_b()
        covered = check_forced_path(row, ("inspect", "b"))
        self.assertEqual(covered["client"], 2)
        self.assertFalse(covered["unpriced_receipt"])
        row["variant"] = "omit_b"
        omitted = check_forced_path(row, ("inspect", "b"))
        self.assertEqual(omitted["client"], 2)
        self.assertTrue(omitted["unpriced_receipt"])

    def test_client_ledger_corruption_breaks_an_otherwise_successful_reply(self):
        for mutation in ("wrong_payload", "duplicate", "partial", "wrong_worker"):
            with self.subTest(mutation=mutation):
                row = inspected_b()
                effects = row["effects"]
                if mutation == "wrong_payload":
                    effects[-1]["payload"] = "corrupted"
                elif mutation == "duplicate":
                    effects.append(effects[-1].copy())
                elif mutation == "partial":
                    effects.pop()
                else:
                    effects[-1]["worker"] = row["old_pid"]
                with self.assertRaisesRegex(AuditError, "client ledger"):
                    check_forced_path(row, ("inspect", "b"))

    def test_denied_atomic_command_cannot_partially_execute(self):
        row = inspected_b()
        row["choice"] = "both"
        row["effects"] = row["effects"][:1]
        row["applied"] = {"tick": 4, "executed": [], "backlog": 2}
        denied = check_forced_path(row, ("inspect", "both"))
        self.assertTrue(denied["budget_denial"])
        self.assertIsNone(denied["physical"])
        row["applied"]["executed"] = ["a"]
        with self.assertRaisesRegex(AuditError, "worker application"):
            check_forced_path(row, ("inspect", "both"))


if __name__ == "__main__":
    unittest.main()
