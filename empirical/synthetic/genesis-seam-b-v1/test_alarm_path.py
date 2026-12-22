"""Post-hoc regression and negative controls. No held-out execution."""

from dataclasses import asdict, replace
import json
from pathlib import Path
import unittest
from unittest.mock import patch

import check_alarm_path as check
import run_seam_b as v1


class TestAlarmPath(unittest.TestCase):
    def test_archived_decision_is_invariant_to_silencing(self):
        draws = v1.generate_seed_schedule(1)
        for arm in v1.ARM_CONFIGS:
            original = v1.simulate_arm(draws, arm)
            with patch.object(v1, "sound_prefix_alarm", check.silent):
                self.assertEqual(v1.simulate_arm(draws, arm), original)

    def test_alarm_is_decisive_under_identical_timing_and_shocks(self):
        timely, _, hidden, _ = v1.ARM_CONFIGS[2:]
        for seed in v1.DEV_SEEDS:
            draws = v1.generate_seed_schedule(seed)
            for arm in v1.ARM_CONFIGS[2:]:
                reference = v1.simulate_arm(draws, arm)
                for key, value in asdict(check.simulate_boundary(draws, arm)).items():
                    self.assertEqual(value, reference[key], (seed, arm.name, key))
            live = check.simulate_boundary(draws, timely)
            muted = check.simulate_boundary(draws, timely, check.silent)
            self.assertEqual(muted, check.simulate_boundary(draws, hidden))
            self.assertEqual(muted.contained_waves, 0)
            self.assertGreater(live.contained_waves, muted.contained_waves)
            self.assertGreater(live.living_hosts, muted.living_hosts)
            noisy = check.simulate_boundary(draws, timely, lambda tag, flag: True)
            self.assertEqual(noisy.sound_alarm_false_positives, v1.N_HOSTS)
            self.assertEqual(noisy.benign_alive, 0)

    def test_window_includes_last_tick_only(self):
        draws = v1.generate_seed_schedule(1)
        arm = v1.ARM_CONFIGS[3]
        for delay, contained in ((arm.window_w - 1, v1.N_HOSTS), (arm.window_w, 0)):
            waves = tuple((replace(ws[0], drops_delayed=0, delay_delayed=delay),)
                          for ws in draws.waves)
            result = check.simulate_boundary(replace(draws, waves=waves), arm)
            self.assertEqual(result.contained_waves, contained)
            self.assertEqual(result.uncontained_waves, v1.N_HOSTS - contained)

    def test_archived_bursts_belong_to_four_distinct_seeds(self):
        path = Path(__file__).parent / "results" / "seam_b_heldout.json"
        rows = json.loads(path.read_text())["per_arm_runs"][v1.ARM_CONFIGS[0].name]
        self.assertEqual(
            [(r["seed"], r["uncontained_waves"], r["bankrupt_hosts"]) for r in rows
             if r["uncontained_waves"] or r["bankrupt_hosts"]],
            [(60011, 1, 1), (60012, 1, 0), (60018, 1, 0), (60023, 1, 0)],
        )
