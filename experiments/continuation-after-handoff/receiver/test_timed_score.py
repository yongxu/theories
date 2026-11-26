"""AI-written invented evidence for the prospective wall-clock scorer."""

import json
import unittest

from timed_score import evaluate


def fixture(pair, arm):
    def process(role, args, pid, start, end, reply):
        return {"role": role, "argv": ["/cli/redis-cli", "-s", "/s", "-2", "--json", *args],
                "pid": pid, "start_ns": start * 1_000_000, "exit_ns": end * 1_000_000,
                "reply": reply, "stdout": json.dumps(reply) + "\n", "stderr": "",
                "returncode": 0, "timed_out": False, "json_ok": True}
    fast = arm == "fast"
    wait = 20 if fast else 550
    stream = f"s{pair}-{arm}"
    pending = f"p{pair}-{arm}"
    fields = [["1-0", ["payload", "msg"]]]
    reply = [[stream, fields]]
    after = 9 + wait
    s, l = (4, 5) if pair % 2 == 0 else (5, 4)
    row = {
        "pair": pair, "arm": arm, "order": int((pair % 2 == 0) != fast),
        "stream": stream, "pending_key": pending, "payload": "msg", "delay_ms": wait,
        "ready_ns": 9_000_000, "target_ns": after * 1_000_000, "blocked_clients": 2,
        "short_ms": 180, "long_ms": 1800, "error": None,
        "cli_version": "redis-cli fixture", "redis_version": "fixture", "dispatch_slip_ns": 0,
        "trial_start_ns": 500_000, "trial_end_ns": (after + 8) * 1_000_000,
        "prior": process("prior", ["RPUSH", pending, "msg"], 11, 1, 3, 1),
        "short": process("short", ["XREAD", "BLOCK", "180", "STREAMS", stream, "0-0"],
                         12, s, after + 3 if fast else 186, reply if fast else None),
        "long": process("long", ["XREAD", "BLOCK", "1800", "STREAMS", stream, "0-0"],
                        13, l, after + 4, reply),
        "publish": process("publish", ["EVAL", "fixture", "2", pending, stream],
                           14, after, after + 2, "1-0"),
        "ledger": fields, "outstanding": 0,
    }
    offset = (2 * pair + row["order"]) * 3_000_000_000
    for key in ("ready_ns", "target_ns", "trial_start_ns", "trial_end_ns"):
        row[key] += offset
    for role in ("prior", "short", "long", "publish"):
        row[role]["start_ns"] += offset
        row[role]["exit_ns"] += offset
    return row


class TimedScoreTest(unittest.TestCase):
    def setUp(self):
        self.rows = [fixture(i, arm) for i in range(8) for arm in ("fast", "delayed")]

    def test_held_pair_and_whole_trial_duration(self):
        s = evaluate(self.rows)
        self.assertEqual(s["verdict"], "SUPPORTED")
        self.assertEqual(s["pair_counts"], {"matched": 8})
        self.assertEqual(s["trials"][0]["short"], "received")
        self.assertEqual(s["trials"][1]["short"], "timeout")
        self.assertEqual(s["trials"][0]["trial_elapsed_ms"], 36.5)

    def test_fast_timeout_and_wrong_payload_are_observed_deviations(self):
        self.rows[0]["short"].update(reply=None, stdout="null\n")
        wrong = [["other-stream", [["1-0", ["payload", "other"]]]]]
        self.rows[1]["long"].update(reply=wrong, stdout=json.dumps(wrong))
        s = evaluate(self.rows)
        self.assertEqual(s["verdict"], "DEFEATED")
        self.assertEqual(s["trial_counts"], {"matched": 14, "deviated": 2})
        self.assertEqual(s["pairs"][0]["delayed_long"], "unexpected")

    def test_invalid_registration_and_missing_record_never_dropped(self):
        self.rows[0]["blocked_clients"] = 1
        self.rows.pop(1)
        s = evaluate(self.rows)
        self.assertEqual(s["verdict"], "INVALID_INSTRUMENTATION")
        self.assertEqual(len(s["trials"]), 16)
        self.assertEqual(s["trial_counts"]["invalid"], 2)

    def test_raw_stdout_disagreement_is_instrumentation_failure(self):
        self.rows[0]["short"]["stdout"] = "null\n"
        self.assertEqual(evaluate(self.rows)["trials"][0]["status"], "invalid")


if __name__ == "__main__":
    unittest.main()
