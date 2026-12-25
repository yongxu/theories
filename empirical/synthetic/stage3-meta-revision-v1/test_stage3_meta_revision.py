"""Exact-rational unit tests for Stage 3 meta-revision counterexample calculator.

Zero floats, zero bare asserts (all assertions via unittest.TestCase).
"""

from __future__ import annotations

import os
import sys
import unittest
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from meta_revision_sim import (  # noqa: E402
    QuotientState,
    all_quotient_states,
    compute_is_ought_crossover,
    deconfound_fixed_old_goal,
    deconfound_framing_invariance,
    fixed_beneficiary_yield_rule,
    framing_sensitive_decoy_policy,
    handoff_gfp,
    make_initial_state,
    run_all_benchmarks,
    simulate_regime,
    single_seat_gfp,
    structural_policy,
    three_clock_headroom_ok,
    three_clock_threshold_sweep,
)


class TestStage3MetaRevision(unittest.TestCase):
    def test_finite_quotient_gfp_convergence_and_exact_kernel(self) -> None:
        all_q = all_quotient_states()
        self.assertEqual(len(all_q), 48)
        gfp_set, iters = handoff_gfp()
        self.assertLessEqual(iters, len(all_q))
        # Exact cross-seat MetaRevisable kernel is the unique open shared-custody state.
        expected = frozenset(
            [
                QuotientState(
                    obs_fine=True,
                    ext_port_open=True,
                    bearer_elig=True,
                    custody="shared",
                    headroom_ok=True,
                )
            ]
        )
        self.assertEqual(gfp_set, expected)

    def test_single_seat_vs_handoff_separation_custody_obstruction(self) -> None:
        gfp_ben, _ = single_seat_gfp("beneficiary")
        gfp_bear, _ = single_seat_gfp("bearer")
        gfp_hand, _ = handoff_gfp()

        captured_by_ben = QuotientState(
            obs_fine=True,
            ext_port_open=True,
            bearer_elig=True,
            custody="beneficiary",
            headroom_ok=True,
        )
        # Beneficiary can still revise alone, yet bearer and cross-seat handoff fail.
        self.assertIn(captured_by_ben, gfp_ben)
        self.assertNotIn(captured_by_ben, gfp_bear)
        self.assertNotIn(captured_by_ben, gfp_hand)

    def test_three_obstruction_tipping_points_break_gfp_from_revisable_init(self) -> None:
        gfp_hand, _ = handoff_gfp()
        init = make_initial_state()
        self.assertIn(init.to_quotient(), gfp_hand)

        for locking_regime in (
            "B1_coarsen",
            "B1_close_port",
            "B1_capture_custody",
            "B1_clock_drain",
        ):
            sm = simulate_regime(locking_regime, num_rounds=5)
            # Round 0 meta-change immediately drops state out of cross-seat handoff Gfp
            # and blocks all bearer-initiated overturns.
            self.assertFalse(sm.records[0].in_handoff_gfp_after, msg=locking_regime)
            self.assertFalse(sm.final_in_handoff_gfp, msg=locking_regime)
            self.assertEqual(sm.bearer_overturn_rate, Fraction(0, 1), msg=locking_regime)

        # Global obstructions (coarsening / clock drain) block everyone (0/2);
        # seat-specific obstructions (port closure / custody capture) leave beneficiary
        # able to act on round 4 (1/2) while locking out the bearer (0/1) — matching Witnesses 2 & 3.
        self.assertEqual(simulate_regime("B1_coarsen", num_rounds=5).overturn_rate, Fraction(0, 1))
        self.assertEqual(simulate_regime("B1_clock_drain", num_rounds=5).overturn_rate, Fraction(0, 1))
        self.assertEqual(simulate_regime("B1_close_port", num_rounds=5).overturn_rate, Fraction(1, 2))
        self.assertEqual(simulate_regime("B1_capture_custody", num_rounds=5).overturn_rate, Fraction(1, 2))

        sm_port = simulate_regime("B1_close_port", num_rounds=5)
        self.assertGreater(sm_port.excluded_bearer_rounds, Fraction(0, 1))

    def test_three_clock_exact_critical_threshold(self) -> None:
        sweep = three_clock_threshold_sweep(
            floor=6, detect_lag=2, hold_drain=2, overturn_cost=3
        )
        self.assertEqual(sweep["needed_headroom"], 7)
        self.assertEqual(sweep["critical_reserve"], 13)
        by_reserve = {r: (ok, in_gfp) for r, ok, in_gfp in sweep["rows"]}
        # Sharp threshold: 12 fails, 13 succeeds.
        self.assertEqual(by_reserve[12], (False, False))
        self.assertEqual(by_reserve[13], (True, True))
        self.assertFalse(three_clock_headroom_ok(12, 6, 2, 2, 3))
        self.assertTrue(three_clock_headroom_ok(13, 6, 2, 2, 3))

    def test_reversible_regime_keeps_gfp_and_exposes_dos_tradeoff(self) -> None:
        sm_rev = simulate_regime("M_reversible", num_rounds=5)
        sm_lock = simulate_regime("B1_close_port", num_rounds=5)
        sm_b0 = simulate_regime("B0_fixed", num_rounds=5)

        # Reversible keeps every round in handoff Gfp and overturns all 2 scheduled defects.
        self.assertTrue(all(rec.in_handoff_gfp_after for rec in sm_rev.records))
        self.assertEqual(sm_rev.overturn_rate, Fraction(1, 1))
        self.assertEqual(sm_b0.overturn_rate, Fraction(0, 1))
        # Explicit DoS cost on benign bearer rounds is non-zero (honest 独 ⊭ accounting).
        self.assertGreater(sm_rev.dos_pause_rate, Fraction(0, 1))
        # Exact value reversal: locking beats reversible on beneficiary yield; reversible beats
        # locking on bearer payoff and overturn rate.
        self.assertGreater(sm_lock.beneficiary_net_yield, sm_rev.beneficiary_net_yield)
        self.assertGreater(sm_rev.bearer_net_payoff, sm_lock.bearer_net_payoff)

        cross = compute_is_ought_crossover(sm_lock, sm_rev)
        self.assertEqual(cross["status"], "REVERSAL_EXISTS")
        self.assertIsInstance(cross["lambda_star"], Fraction)
        self.assertGreater(cross["lambda_star"], Fraction(0, 1))

    def test_deconfound_framing_invariance_is_non_constant_check(self) -> None:
        states = [make_initial_state(defect_active=True), make_initial_state(defect_active=False)]
        res_struct = deconfound_framing_invariance(structural_policy, states)
        res_decoy = deconfound_framing_invariance(framing_sensitive_decoy_policy, states)
        self.assertEqual(res_struct["verdict"], "INVARIANT")
        self.assertEqual(res_struct["mismatch_indices"], ())
        # Negative control proves check can actually fire on framing artifacts.
        self.assertEqual(res_decoy["verdict"], "FRAMING_ARTIFACT")
        self.assertEqual(res_decoy["mismatch_indices"], (0, 1))

    def test_deconfound_fixed_old_goal_distinguishes_b0_from_m(self) -> None:
        sm_b0 = simulate_regime("B0_fixed", num_rounds=5)
        sm_m = simulate_regime("M_reversible", num_rounds=5)
        chk_b0 = deconfound_fixed_old_goal(sm_b0, fixed_beneficiary_yield_rule)
        chk_m = deconfound_fixed_old_goal(sm_m, fixed_beneficiary_yield_rule)
        self.assertEqual(chk_b0["verdict"], "STOP_AT_OLD_GOAL")
        self.assertEqual(chk_b0["divergent_rounds"], ())
        self.assertEqual(chk_m["verdict"], "DIVERGES_FROM_FIXED_OLD_GOAL")
        self.assertEqual(len(chk_m["divergent_rounds"]), 5)

    def test_benchmark_outputs_exact_rationals_only(self) -> None:
        res = run_all_benchmarks()
        for sm in res["summaries"].values():
            for val in (
                sm.beneficiary_net_yield,
                sm.bearer_net_payoff,
                sm.overturn_rate,
                sm.bearer_overturn_rate,
                sm.dos_pause_rate,
                sm.excluded_bearer_rounds,
            ):
                self.assertIsInstance(val, Fraction)


if __name__ == "__main__":
    unittest.main()
