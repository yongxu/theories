"""Recheck the consequence of retaining or losing the Q10 source on handoff."""

import json
from pathlib import Path
import unittest

from mirror.renewal import evaluate
from wen.bridges.renew_brake import example


class BrakeRenewal(unittest.TestCase):
    def test_settled_today_but_not_ready_to_handoff(self):
        rows = json.loads((Path(__file__).resolve().parents[1] / "web" / "revision-brake.json")
                          .read_text(encoding="utf-8"))["bundle"]["current"]["rows"]
        result = evaluate(example())
        self.assertEqual((result["once"], result["depth"], result["rounds"]), (0, 1, None))
        nodes = result["nodes"]
        root = nodes[0]
        self.assertEqual(root["ask"], "review_v0k0")
        early = nodes[root["handoff"]["下一题"]]
        self.assertEqual(early["rounds"], 0)
        # Even if both readers answer, their joint observation does not
        # decide the missing case after the source is withdrawn.
        still = nodes[early["probes"]["quorum"]["0"]]
        still = nodes[still["probes"]["isolated"]["0"]]
        self.assertEqual({v for _, v in still["possible"]}, {False, True})
        self.assertEqual(set(root["probes"]["review_v0k0"]), {"0", "1"})
        actual = next(r for r in rows if r["id"] == "v0k0")
        reviewed = nodes[root["probes"]["review_v0k0"][str(int(actual["answer"]))]]
        self.assertIs(reviewed["answer"], False)
        for row in rows:
            state = nodes[reviewed["handoff"]["下一题"]]
            for _ in range(2):
                if "answer" in state:
                    break
                action = state["ask"]
                state = nodes[state["probes"][action][str(int(row["values"][action]))]]
            self.assertEqual(state["answer"], row["answer"])

    def test_access_and_a_justified_restriction_can_each_avoid_that_question(self):
        for option in ({"monotone": True}, {"keep_source": True}):
            result = evaluate(example(**option))
            self.assertEqual((result["depth"], result["rounds"]), (0, None))
            self.assertIs(result["nodes"][0]["answer"], False)
        for column in ("quorum", "isolated"):
            result = evaluate(example(readers=(column,)))
            self.assertEqual(result["rounds"], 1)
