"""AI-written input/output tests for the isolated decision processes."""

import json
from pathlib import Path
import subprocess
import sys
import unittest


WORKER = Path(__file__).resolve().parents[1] / "worker.py"
ACCEPTED = {"accepted": True}
APPLIED = {"applied": True}
DONE = {"op": "done"}


def run_worker(generation, strategy, replies):
    stream = "".join(json.dumps(reply) + "\n" for reply in replies)
    result = subprocess.run(
        [sys.executable, "-B", "-O", str(WORKER), generation, strategy],
        input=stream, capture_output=True, text=True, timeout=5,
    )
    return result.returncode, [json.loads(line) for line in result.stdout.splitlines()]


class IsolatedWorkerTest(unittest.TestCase):
    def check_sequence(self, arm, rights, signal, remaining, expected):
        replies = [rights, ACCEPTED, {"signal": signal}, *remaining]
        code, requests = run_worker("new", arm, replies)
        self.assertEqual(code, 0)
        self.assertEqual(requests, [
            {"op": "permissions"}, {"op": "dispatch", "tick": 1},
            {"op": "challenge"}, *expected, DONE,
        ])

    def test_predecessor_needs_both_measured_receipts(self):
        for repair in ("preserve", "spend"):
            replies = [{"pending": 3, "delivered": 0}, {"delivered": 1, "credits": 1}]
            code, requests = run_worker("old", repair, replies)
            self.assertEqual((code, requests), (0, [
                {"op": "blocked"}, {"op": "bootstrap", "repair": repair}, DONE,
            ]))
        code, requests = run_worker("old", "spend", [{"pending": 0, "delivered": 0}])
        self.assertNotEqual(code, 0)
        self.assertNotIn(DONE, requests)

    def test_local_and_silenced_see_same_positive_receipt(self):
        rights = {"grant": True, "witness": True}
        actions = [{"op": "correct"}, {"op": "dispatch", "tick": 2}]
        self.check_sequence("local", rights, True, [APPLIED, ACCEPTED], actions)
        self.check_sequence("silenced", rights, True, [], [])
        self.check_sequence("native", rights, True, [APPLIED, ACCEPTED], actions)

    def test_native_quiet_fallback_matches_periodic(self):
        rights = {"grant": True, "witness": False}
        actions = [{"op": "audit"}, {"op": "correct"}, {"op": "dispatch", "tick": 3}]
        for arm in ("periodic", "native"):
            self.check_sequence(arm, rights, False, [{"drift": True}, APPLIED, ACCEPTED], actions)
            self.check_sequence(arm, rights, False, [{"drift": False}], [{"op": "audit"}])
        self.check_sequence("local", rights, False, [], [])

    def test_diagnostic_right_without_correction_grant(self):
        rights = {"grant": False, "witness": True}
        self.check_sequence("local", rights, True, [], [])
        self.check_sequence("native", rights, True, [{"drift": True}], [{"op": "audit"}])

    def test_observation_boundary_rejects_outcomes_and_unlicensed_signal(self):
        rights = {"grant": True, "witness": False}
        for replies in ([rights, {"accepted": True, "backlog": 0}],
                        [rights, ACCEPTED, {"signal": True}]):
            code, requests = run_worker("new", "local", replies)
            self.assertNotEqual(code, 0)
            self.assertNotIn(DONE, requests)


if __name__ == "__main__":
    unittest.main()
