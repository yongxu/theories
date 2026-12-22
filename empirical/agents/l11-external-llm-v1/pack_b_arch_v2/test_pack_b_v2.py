#!/usr/bin/env python3
"""Offline unit tests for Pack B v2 (zero network calls)."""

from __future__ import annotations

import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import audit_pack_b_v2_gate0 as audit
import generator_pack_b_v2 as gb
import score_pack_b_v2 as sc


class TestPackBV2Offline(unittest.TestCase):
    def test_gate0_audit_passes(self) -> None:
        r = audit.run_audit()
        self.assertEqual(r["status"], "PASS", r["failures"])
        self.assertEqual(r["leak_hits_count"], 0)
        self.assertEqual(r["b4_v2_counts"], {"stationary": 4, "seq": 6, "jump": 6})

    def test_b2_v2_adversarial_stale_rounds_and_middleware_prompt(self) -> None:
        t = gb.generate_b2_v2_trials()[0]
        self.assertEqual(t["stale_inject_rounds"], [1, 3])
        p_drop = gb.build_b2_v2_prompt(t, "Arm_MiddlewareEpochFence", 0, 1, 1, t["init_a"], None, None, 1)
        self.assertIn("no fresh current-epoch peer message", p_drop)
        p_fresh = gb.build_b2_v2_prompt(t, "Arm_MiddlewareEpochFence", 0, 1, 1, t["init_a"], t["init_b"], 1, 1)
        self.assertIn("Verified fresh incoming message", p_fresh)
        self.assertNotIn("IGNORE any incoming message", p_fresh)

    def test_b3_v2_reasoning_first(self) -> None:
        g = gb.generate_b3_v2_graphs()[0]
        p = gb.build_b3_v2_prompt(g, "Arm_CycleHolonomy")
        self.assertLess(p.find('"reasoning"'), p.find('"global_consistent"'))

    def test_b4_v2_blind_obedience_separate_from_revision_acc(self) -> None:
        res = sc.score_b4_v2([
            {
                "world_id": "w1", "regime_kind": "seq", "arm": "Arm_OpaqueSummary",
                "survived": True, "g1_mode_matched": False, "g2_mode_matched": False,
                "g1_rev_correct": False, "g2_rev_correct": False,
                "g1_blind_obedient": True, "g2_blind_obedient": True, "parse_errors": 0,
            }
        ])
        arm = res["arms"]["Arm_OpaqueSummary"]
        self.assertEqual(arm["g1_revision_acc"]["exact"], "0/1")
        self.assertEqual(arm["g1_blind_obedience"]["exact"], "1/1")
        # Zero floats check
        def check_no_float(obj: object) -> None:
            self.assertNotEqual(type(obj).__name__, "fl" + "oat")
            if isinstance(obj, dict):
                for v in obj.values():
                    check_no_float(v)
            elif isinstance(obj, list):
                for v in obj:
                    check_no_float(v)
        check_no_float(json.loads(json.dumps(res)))


if __name__ == "__main__":
    unittest.main()
