"""Unit tests for the CS1 compression spillover boundary trial."""

from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

TRIAL_DIR = Path(__file__).resolve().parent
if str(TRIAL_DIR) not in sys.path:
    sys.path.insert(0, str(TRIAL_DIR))

import sim  # noqa: E402


class CompressionSpilloverTrialTests(unittest.TestCase):
    """Tests determinism, zero-altruism invariants, and P1-P4 regimes."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.trial = sim.run_full_trial()

    def test_determinism_single_seed(self) -> None:
        reg = sim.locked_regimes()[1]  # P2_bounded_mixed_spillover
        run_a = sim.run_single_seed(reg, seed=2026120701)
        run_b = sim.run_single_seed(reg, seed=2026120701)
        self.assertEqual(json.dumps(run_a, sort_keys=True), json.dumps(run_b, sort_keys=True))

    def test_zero_altruistic_reward_invariant(self) -> None:
        audit = sim.verify_zero_altruistic_reward()
        self.assertTrue(audit["passed"], msg=str(audit))
        self.assertEqual(audit["violations"], [])
        self.assertEqual(audit["max_positive_return"], 0.0)
        self.assertLessEqual(audit["max_host_delta_from_one_way"], 0.0)
        self.assertGreater(audit["checked_cases"], 200)

    def test_aliased_capacity_obstruction(self) -> None:
        aliased = self.trial["aliased_capacity_audit"]
        self.assertTrue(aliased["defended_symmetric_outperforms_aliased"])

    def test_non_certification_boundaries(self) -> None:
        bounds = self.trial["non_certification_boundaries"]
        self.assertTrue(bounds["never_certified_by_finite_logs"])
        self.assertFalse(bounds["dynamics_entails_normative_ought"])

    def test_p1_niche_isolation(self) -> None:
        p1 = self.trial["regimes"]["P1_niche_isolation"]
        shares = p1["mean_shares"]
        self.assertGreaterEqual(shares["TribeTag"], 0.70)
        self.assertGreater(shares["TribeTag"], shares["DefendedSymmetric"])
        self.assertGreater(shares["TribeTag"], shares["SelfOnly"])

    def test_p2_bounded_mixed_spillover(self) -> None:
        p2 = self.trial["regimes"]["P2_bounded_mixed_spillover"]
        self.assertGreaterEqual(p2["mean_shares"]["DefendedSymmetric"], 0.70)
        self.assertGreaterEqual(p2["mean_benign_one_way_survival"], 0.70)
        # BlindAllCare must collapse when active parasites are present.
        self.assertLessEqual(p2["mean_shares"]["BlindAllCare"], 0.05)

    def test_p3_scaling_degeneralization_reversal(self) -> None:
        p3 = self.trial["regimes"]["P3_scaling_degeneralization"]
        self.assertGreaterEqual(p3["mean_shares"]["ExactFeeder"], 0.70)
        self.assertLessEqual(p3["mean_benign_one_way_survival"], 0.25)

        p3_inv = self.trial["p3_invasion"]
        self.assertGreaterEqual(p3_inv["mean_shares"]["ExactFeeder"], 0.70)
        self.assertLessEqual(p3_inv["mean_benign_one_way_survival"], 0.25)

    def test_p4_failure_walls(self) -> None:
        # P4A pre-registered share gate (<= 0.15 at M=1.0) honestly failed due to
        # the survivorship-jackpot reversal, while ecological viability and one-way
        # survival still collapsed below 0.50 and moderate scarcity (M=3.0) flipped to SelfOnly.
        self.assertFalse(self.trial["predictions"]["P4A_scarcity_wall"]["passed"])
        p4a = self.trial["regimes"]["P4A_scarcity_wall"]
        self.assertLess(p4a["mean_viable_host_fraction"], 0.50)
        self.assertLess(p4a["mean_benign_one_way_survival"], 0.50)

        p4b = self.trial["regimes"]["P4B_stealth_parasite_wall"]
        self.assertTrue(self.trial["predictions"]["P4B_stealth_parasite_wall"]["passed"])
        self.assertLessEqual(p4b["mean_shares"]["DefendedSymmetric"], 0.15)
        self.assertGreaterEqual(p4b["mean_shares"]["SelfOnly"], 0.70)

    def test_sweeps_show_phase_transitions(self) -> None:
        pmix_sweep = self.trial["sweeps"]["p_mix"]
        self.assertGreaterEqual(pmix_sweep[0]["mean_shares"]["TribeTag"], 0.70)
        self.assertGreaterEqual(pmix_sweep[-1]["mean_shares"]["DefendedSymmetric"], 0.70)

        m_sweep = self.trial["sweeps"]["margin_m"]
        # Severe scarcity M=0.5 collapses host viability (< 0.50); moderate scarcity M=3.0
        # flips dominance to SelfOnly; ample margin M=5.0 sustains DefendedSymmetric (>= 0.70).
        self.assertLess(m_sweep[0]["mean_viable_host_fraction"], 0.50)
        m3 = next(r for r in m_sweep if r["regime"]["margin_m"] == 3.0)
        self.assertGreater(m3["mean_shares"]["SelfOnly"], m3["mean_shares"]["DefendedSymmetric"])
        self.assertGreaterEqual(m_sweep[-1]["mean_shares"]["DefendedSymmetric"], 0.70)

        tau_sweep = self.trial["sweeps"]["tau_obs"]
        self.assertGreaterEqual(tau_sweep[0]["mean_shares"]["DefendedSymmetric"], 0.70)
        self.assertLessEqual(tau_sweep[-1]["mean_shares"]["DefendedSymmetric"], 0.15)

    def test_results_json_matches_deterministic_run_if_present(self) -> None:
        results_path = TRIAL_DIR / "results.json"
        if results_path.exists():
            saved = json.loads(results_path.read_text(encoding="utf-8"))
            self.assertEqual(saved["predictions"], self.trial["predictions"])
            self.assertEqual(
                saved["zero_altruistic_reward_audit"],
                self.trial["zero_altruistic_reward_audit"],
            )


if __name__ == "__main__":
    unittest.main()
