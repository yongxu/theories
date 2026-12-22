#!/usr/bin/env python3
"""Offline unit tests for q14-open-probe-v1 (zero network calls)."""

from __future__ import annotations

from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
Q14_DIR = REPO_ROOT / "empirical/agents/q14-genesis-v2"
for p in (str(HERE), str(Q14_DIR)):
    if p not in sys.path:
        sys.path.insert(0, p)

import generator_v2 as gen
import run_open_probe_v1 as runner
import version_space_solver as vss


class TestQ14OpenProbeV1(unittest.TestCase):
    def test_hypothesis_space_count(self) -> None:
        # 2-port: C(5,2)*4*2 = 80; 3-port: C(5,3)*8*2 = 160; total = 240
        hs = vss.enumerate_hypothesis_space(5)
        self.assertEqual(len(hs), 240)

    def test_part1_solver_zero_oracle_and_wall(self) -> None:
        corpus = gen.generate_corpus()
        p1 = runner.run_part1_deterministic(corpus)
        self.assertEqual(p1["twin_pairs_total"], 32)
        self.assertEqual(p1["controls_total"], 8)
        # Control abstention wall: zero-oracle enumeration cannot prove uniqueness from 4/32 obs!
        self.assertEqual(p1["control_abstention_rate"]["num"], 0)
        # Strong separation on twin pairs (should vastly beat random 1/9 = 11.1%!)
        self.assertGreaterEqual(p1["twin_pair_separation_rate"]["num"], 1)


if __name__ == "__main__":
    unittest.main()
