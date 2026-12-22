"""Counterfactual checks, separate from the v1 registration and holdout."""

import unittest
from unittest.mock import patch

import check_coupling as check
import run_seam_b_coupled as v1


class TestCouplingControls(unittest.TestCase):
    def test_direct_payoff_audit_reads_simulator(self):
        check.audit_immediate_reward()
        archived = v1._simulate_arm

        def bonus(*args, **kwargs):
            row = archived(*args, **kwargs)
            row["mean_final_reserve"] += row["partner_alive_final"]
            return row

        with patch.object(v1, "_simulate_arm", bonus):
            with self.assertRaisesRegex(ValueError, "unexpected partner effect"):
                check.audit_immediate_reward()

    def test_random_is_distinct_from_fixed_early_drop(self):
        self.assertEqual(check.early_drop_advantage(), 72)
        for seed in v1.DEV_SEEDS:
            draws = v1._generate_seed_draws(seed)
            random = check.simulate(draws, "random")
            self.assertEqual(random, v1._simulate_arm(
                draws, coupled=True, keep_policy=False, upkeep=v1.UPKEEP_AFFORDABLE))
            early, keep = check.simulate(draws, 0), check.simulate(draws, "keep")
            self.assertEqual((early["bankrupt_hosts"], keep["bankrupt_hosts"]), (0, 0))
            self.assertEqual(early["mean_final_reserve"] - keep["mean_final_reserve"], 72)
            self.assertLess(random["mean_reserve_calm"], early["mean_reserve_calm"])

    def test_late_drop_can_pay_both_costs(self):
        # 16 + 30*1 - 1 = 45. Dropping now exposes both shocks: 45 -> 24 -> 3.
        draws = check.controlled_draws([-1] + [0] * (v1.T_TICKS - 1))
        for n, expected in ((30, 45), (31, 24), (32, 0)):
            late = check.simulate(draws, 30, ticks=n)
            self.assertEqual(late["mean_final_reserve"], expected)
        self.assertEqual(check.simulate(draws, 30)["bankrupt_hosts"], v1.N_HOSTS)
        self.assertEqual(check.simulate(draws, 30, coupled=False)["bankrupt_hosts"], 0)
        for policy in ("keep", 0):
            self.assertEqual(check.simulate(draws, policy)["bankrupt_hosts"], 0)
        # Same action, coupled versus isolated. The first shock is invisible at tick 29.
        self.assertEqual(check.simulate(draws, 30, ticks=30),
                         check.simulate(draws, 30, ticks=30, coupled=False))

    def test_deficit_is_paid_from_reserve(self):
        draws = check.controlled_draws([0] * v1.T_TICKS)
        for n, expected in ((12, v1.FLOOR), (13, 0)):
            row = check.simulate(draws, "keep", upkeep=v1.UPKEEP_UNAFFORDABLE, ticks=n)
            self.assertEqual(row["mean_final_reserve"], expected)
