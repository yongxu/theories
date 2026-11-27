#!/usr/bin/env python3
"""Unit & falsifier tests for `experiments/cognitive-flow-lab/` (-O-safe)."""
from __future__ import annotations

from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_cognitive_flow_lab as lab  # noqa: E402


class TestCognitiveFlowLab(unittest.TestCase):
    def test_no_hardcoded_user_paths(self) -> None:
        user_prefix = "/" + "Users/"
        self.assertNotIn(user_prefix, Path(__file__).read_text(encoding="utf-8"))
        self.assertNotIn(user_prefix, (HERE / "run_cognitive_flow_lab.py").read_text(encoding="utf-8"))

    def test_cf1_orthogonality_and_sensitization(self) -> None:
        cf1 = lab.run_cf1_inner_ecology()
        self.assertEqual(cf1["pinwheel_2_3_7_metabolic_survival"], 1.0)
        self.assertEqual(cf1["pinwheel_2_3_7_attentional_viability"], 0.0)
        self.assertEqual(cf1["dyadic_2_4_4_joint_viability"], 1.0)
        self.assertEqual(cf1["sensitized_habit_rival_starvation_rate"], 1.0)
        self.assertEqual(cf1["posterior_two_step_unlock_rate"], 1.0)

    def test_cf2_rescue_and_false_alarm_boundary_wall(self) -> None:
        cf2 = lab.run_cf2_flow_steering()
        self.assertEqual(cf2["clean_rescue_epiphenomenal_survival"], 0.0)
        self.assertEqual(cf2["clean_rescue_direct_steer_survival"], 0.0)
        self.assertEqual(cf2["clean_rescue_inhibitory_hold_survival"], 1.0)
        self.assertLess(cf2["chronic_false_alarm_hold_survival"], 0.700)
        self.assertEqual(cf2["chronic_false_alarm_verdict"], "DEFEATED_BOUNDARY_WALL")

    def test_cf3_metacognition_and_xor_stall_wall(self) -> None:
        cf3 = lab.run_cf3_metacognition()
        self.assertLessEqual(cf3["self_sealing_metacog_survival"], cf3["coarse_fixed_survival"])
        self.assertEqual(cf3["unbounded_diagonal_tower_survival"], 0.0)
        self.assertEqual(cf3["tension_split_metacog_survival"], 1.0)
        self.assertEqual(cf3["xor_greedy_1probe_escape_rate"], 0.0)
        self.assertEqual(cf3["xor_2probe_dp_escape_rate"], 1.0)

    def test_full_suite_deterministic_reproducibility(self) -> None:
        r1 = lab.run_all()
        r2 = lab.run_all()
        self.assertEqual(r1, r2)


if __name__ == "__main__":
    unittest.main()
