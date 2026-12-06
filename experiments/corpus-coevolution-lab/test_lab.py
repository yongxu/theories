#!/usr/bin/env python3
"""Unit tests for the pre-registered Corpus <-> Model co-evolution lab (`WM4`)."""

from __future__ import annotations

import json
import pathlib
import sys
import unittest

LAB_DIR = pathlib.Path(__file__).resolve().parent
if str(LAB_DIR) not in sys.path:
    sys.path.insert(0, str(LAB_DIR))

import run_lab  # noqa: E402
from prc11_bridge import exercise_prc11_open_locus_bridge  # noqa: E402


class TestCorpusCoevolutionLab(unittest.TestCase):
    def test_freeze_hashes_intact_and_determinism(self) -> None:
        verified = run_lab._verify_freeze_integrity()
        self.assertEqual(len(verified), 3)
        res1 = run_lab.run_all()
        res2 = run_lab.run_all()
        self.assertEqual(res1["arms"], res2["arms"])
        self.assertEqual(res1["hypotheses"], res2["hypotheses"])
        self.assertEqual(res1["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

    def test_prc11_open_locus_bridge(self) -> None:
        bridge = exercise_prc11_open_locus_bridge()
        self.assertEqual(bridge["pending_stratum"], "S2")
        self.assertEqual(bridge["pending_category"], "UNMAPPED_YET")
        self.assertTrue(bridge["smuggle_blocked"])
        self.assertEqual(bridge["smuggle_error_code"], "E-FW2-SMUGGLE")
        self.assertTrue(bridge["downgrade_blocked"])
        self.assertEqual(bridge["promoted_stratum"], "S1")
        self.assertEqual(bridge["promoted_category"], "CARRIER")
        self.assertEqual(bridge["promoted_wire_entries"], 1)

    def test_results_json_matches_freeze_arms(self) -> None:
        data = json.loads((LAB_DIR / "results.json").read_text(encoding="utf-8"))
        self.assertEqual(data["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(len(data["arms"]), 11)
        for arm in data["arms"].values():
            self.assertEqual(arm["n_seeds"], 40)


if __name__ == "__main__":
    unittest.main()
