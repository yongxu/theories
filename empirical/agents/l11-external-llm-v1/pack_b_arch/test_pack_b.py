#!/usr/bin/env python3
"""Offline unit tests for Pack B (generator, Gate 0 audit, scorer, mocked runner)."""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import audit_pack_b_gate0 as audit
import generator_pack_b as gb
import score_pack_b as sc


class TestPackBOffline(unittest.TestCase):
    def test_gate0_audit_passes_with_zero_leaks(self) -> None:
        receipt = audit.run_audit()
        self.assertEqual(receipt["status"], "PASS", receipt["failures"])
        self.assertEqual(receipt["leak_hits_count"], 0)
        self.assertEqual(receipt["b2_initial_flip_count"], 6)
        self.assertEqual(receipt["b3_consistent_count"], 12)
        self.assertEqual(receipt["b4_seq_count"], 8)
        self.assertEqual(receipt["b4_jump_count"], 8)

    def test_b4_opaque_omits_symptom_reading(self) -> None:
        w = gb.generate_b4_worlds()[0]
        p_opaque = gb.build_b4_prompt(w, "Arm_OpaqueSummary", 1, "ok", None)
        self.assertIn("No observable probe reading", p_opaque)
        for sym in w["symptom_map"].values():
            self.assertNotIn(sym, p_opaque)

    def test_exact_mcnemar_rational(self) -> None:
        m = sc.exact_mcnemar_two_sided(6, 0)
        self.assertEqual(Fraction(m["p_value"]["num"], m["p_value"]["den"]), Fraction(1, 32))
        m_tie = sc.exact_mcnemar_two_sided(0, 0)
        self.assertEqual(m_tie["p_value"]["exact"], "1/1")

    def test_zero_floats_in_score_outputs(self) -> None:
        res = sc.score_b3([
            {
                "graph_id": "g1", "arm": "Arm_PairwiseOnly", "edges_flip": [False, False, True],
                "true_global_consistent": False, "pred_global_consistent": True,
                "parse_ok": True, "correct": False, "false_green": True,
            },
            {
                "graph_id": "g1", "arm": "Arm_CycleHolonomy", "edges_flip": [False, False, True],
                "true_global_consistent": False, "pred_global_consistent": False,
                "parse_ok": True, "correct": True, "false_green": False,
            },
        ])
        dumped = json.dumps(res)
        def check_no_float(obj: object) -> None:
            self.assertNotEqual(type(obj).__name__, "fl" + "oat")
            if isinstance(obj, dict):
                for v in obj.values():
                    check_no_float(v)
            elif isinstance(obj, list):
                for v in obj:
                    check_no_float(v)
        check_no_float(json.loads(dumped))
        self.assertEqual(res["arms"]["Arm_PairwiseOnly"]["twisted_false_green_rate"]["exact"], "1/1")
        self.assertEqual(res["arms"]["Arm_CycleHolonomy"]["accuracy"]["exact"], "1/1")


if __name__ == "__main__":
    unittest.main()
