"""AI-written synthetic tests for a finite projection, without running the study."""

import unittest
from copy import deepcopy

from runtime_case import diagnose, key, projections


class RuntimeCaseTests(unittest.TestCase):
    def test_dispatch_projection_omits_recipient_deadlines_and_receipt_times(self):
        row = {"trace": [{"worker": "new", "request": {"op": "dispatch", "tick": 2},
                         "reply": {"accepted": True}}],
               "broker_deliveries": [{"kind": "delivery", "id": "x", "payload": "p",
                                      "tick": "2", "worker": "17"}],
               "spec": {"jobs": [{"id": "x", "payload": "p", "due": 3}], "ack_delay": 1},
               "receiver": {"receipts": [{"ack_tick": 3}]}}
        other = deepcopy(row)
        other["spec"]["jobs"][0]["due"] = 2
        coarse, fine = projections(row)
        other_coarse, other_fine = projections(other)
        self.assertEqual(coarse, other_coarse)
        self.assertNotEqual(fine, other_fine)
        other["receiver"]["receipts"][0]["ack_tick"] = 30
        other["broker_deliveries"][0]["worker"] = "82"
        self.assertEqual((other_coarse, other_fine), projections(other))
        a, b = key({"case": 1}), key({"case": 2})
        endpoints = {a: True, b: False}
        split = diagnose([a, b], {a: coarse, b: other_coarse}, endpoints)
        self.assertEqual(split["verdict"], "OBSTRUCTED")
        self.assertEqual(split["pair"]["missed"], {"case": 2})
        self.assertEqual(diagnose([a, b], {a: fine, b: other_fine}, endpoints)["verdict"], "GUARDED")


if __name__ == "__main__":
    unittest.main()
