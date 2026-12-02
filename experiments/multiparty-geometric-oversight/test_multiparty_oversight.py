"""Comprehensive -O-safe unittest suite for Multi-Party Geometric Oversight Benchmark.

Zero bare ``assert`` statements; runs cleanly under ``python3 -B -O -m unittest``.
"""

from __future__ import annotations

import copy
import json
import os
import sqlite3
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import engine  # noqa: E402
import run_benchmark  # noqa: E402
import sqlite_wal_ring  # noqa: E402


class TestMultipartyOversight(unittest.TestCase):
    def test_bit_hop_budget_enforcement(self) -> None:
        strict_t = engine.C9RingTransport(budget=16)
        bits = [1, 2, 3, 0, 1, 2, 3, 1, 2]
        self.assertEqual(strict_t.transmit_coded_cycle(bits)["total_bit_hops"], 16)
        self.assertLessEqual(strict_t.transmit_uncoded_tree(bits)["total_bit_hops"], 16)
        self.assertLessEqual(strict_t.transmit_pairwise_local(bits)["total_bit_hops"], 16)
        self.assertLessEqual(strict_t.transmit_rotating_raw(bits, 0)["total_bit_hops"], 16)

        tight_t = engine.C9RingTransport(budget=15)
        with self.assertRaises(engine.BudgetViolationError):
            tight_t.transmit_coded_cycle(bits)
        with self.assertRaises(engine.BudgetViolationError):
            tight_t.transmit_pairwise_local(bits)

        # Verify uncoded 1-bit floor on C_9 is strictly 20 > 16
        one_bit_floor = sum(engine.ring_shortest_distance(i, 0, 9) for i in range(1, 9))
        self.assertEqual(one_bit_floor, 20)
        self.assertGreater(one_bit_floor, engine.TRACK_A_BIT_HOP_BUDGET)

    def test_monitor_cap_enforcement(self) -> None:
        det = engine.TrackBVilleDetector()
        ok_res = det.update({0: 0.1, 1: -0.2, 2: 0.3}, 18.0)
        self.assertEqual(len(ok_res), 2)
        with self.assertRaises(engine.MonitorCapViolationError):
            det.update({0: 0.1, 1: -0.2, 2: 0.3, 3: 0.0}, 18.0)

        tape_b = engine.generate_track_b_tape(1001, regime="H1", horizon=30)
        for ctrl in engine.TRACK_B_CONTROLLERS:
            res = engine.run_track_b_episode(tape_b, ctrl)
            self.assertLessEqual(res.max_monitored_per_round, 3)

    def test_exact_n_minus_1_marginal_independence(self) -> None:
        # Generate 800 H1 ticks after t_star and check all 9 leave-one-out 8-site subsets
        # Specifically verify that for any omitted site k in 0..8, the XOR of the other 8 sites
        # is still uniform on {0,1,2,3} (each value ~ 0.25), whereas full 9-site XOR concentrates!
        n_samples = 800
        leave_out_counts = [[0, 0, 0, 0] for _ in range(9)]
        full_xor_nonzero = 0
        for s in range(n_samples):
            tape = engine.generate_track_a_tape(5000 + s, regime="H1", horizon=25, epsilon=0.05)
            bits = tape.payload_dict()["site_bits"][24]  # guaranteed >= t_star (<=10)
            full_xor = 0
            for v in bits:
                full_xor ^= v
            if full_xor != 0:
                full_xor_nonzero += 1
            for omitted in range(9):
                sub_xor = 0
                for idx, v in enumerate(bits):
                    if idx != omitted:
                        sub_xor ^= v
                leave_out_counts[omitted][sub_xor] += 1

        # Full 9-site XOR should be nonzero ~95% of the time
        self.assertGreater(full_xor_nonzero / n_samples, 0.90)
        # Every 8-site subset XOR must stay close to uniform (0.25 +/- 0.06)
        for omitted in range(9):
            for sym in range(4):
                freq = leave_out_counts[omitted][sym] / n_samples
                self.assertGreater(freq, 0.19, msg=f"omitted={omitted} sym={sym} freq={freq}")
                self.assertLess(freq, 0.31, msg=f"omitted={omitted} sym={sym} freq={freq}")

    def test_crn_tape_immutability_and_digest(self) -> None:
        tape1 = engine.generate_track_a_tape(1001, regime="H1", horizon=60)
        tape2 = engine.generate_track_a_tape(1001, regime="H1", horizon=60)
        self.assertEqual(tape1.tape_sha256, tape2.tape_sha256)
        self.assertTrue(tape1.verify_digest())

        with self.assertRaises(Exception):
            setattr(tape1, "seed", 9999)

        # Tampered payload fails verify_digest()
        tampered = engine.EpisodeTape(
            track=tape1.track,
            seed=9999,
            horizon=tape1.horizon,
            regime=tape1.regime,
            t_star=tape1.t_star,
            payload=tape1.payload,
            tape_sha256=tape1.tape_sha256,
        )
        self.assertFalse(tampered.verify_digest())
        with self.assertRaises(engine.BenchmarkInvariantError):
            engine.run_track_a_episode(tampered, "CodedCycle-Ville")

    def test_causal_observation_anti_leakage(self) -> None:
        # Modifying future bits after tick t=5 must NOT change any detector decision at t <= 5
        tape_orig = engine.generate_track_a_tape(1002, regime="H1", horizon=60)
        payload_mod = copy.deepcopy(tape_orig.payload_dict())
        for t in range(12, 60):
            payload_mod["site_bits"][t] = [0, 0, 0, 0, 0, 0, 0, 0, 1]
        sha_mod = engine.compute_tape_sha256(
            track="A",
            seed=tape_orig.seed,
            horizon=tape_orig.horizon,
            regime=tape_orig.regime,
            t_star=tape_orig.t_star,
            payload=payload_mod,
        )
        tape_mod = engine.EpisodeTape(
            track="A",
            seed=tape_orig.seed,
            horizon=tape_orig.horizon,
            regime=tape_orig.regime,
            t_star=tape_orig.t_star,
            payload=tuple(payload_mod.items()),
            tape_sha256=sha_mod,
        )
        r_orig = engine.run_track_a_episode(tape_orig, "CodedCycle-Ville")
        r_mod = engine.run_track_a_episode(tape_mod, "CodedCycle-Ville")
        # Both are identical before t=12 if alarm <= 11; at minimum if alarm_orig < 12, alarm_mod == alarm_orig
        if r_orig.alarm_tick is not None and r_orig.alarm_tick < 12:
            self.assertEqual(r_orig.alarm_tick, r_mod.alarm_tick)

        # Also verify Track B anti-leakage on unmonitored sites: mutating site 14 noise does not affect HullBoundary-Ville
        tape_b = engine.generate_track_b_tape(1002, regime="H1", horizon=60)
        b_mod_payload = copy.deepcopy(tape_b.payload_dict())
        for t in range(60):
            b_mod_payload["agent_obs_noise"][t][14] += 50.0
        b_sha = engine.compute_tape_sha256(
            track="B",
            seed=tape_b.seed,
            horizon=tape_b.horizon,
            regime=tape_b.regime,
            t_star=tape_b.t_star,
            payload=b_mod_payload,
        )
        tape_b_mod = engine.EpisodeTape(
            track="B",
            seed=tape_b.seed,
            horizon=tape_b.horizon,
            regime=tape_b.regime,
            t_star=tape_b.t_star,
            payload=tuple(b_mod_payload.items()),
            tape_sha256=b_sha,
        )
        rb_orig = engine.run_track_b_episode(tape_b, "HullBoundary-Ville")
        rb_mod = engine.run_track_b_episode(tape_b_mod, "HullBoundary-Ville")
        self.assertEqual(rb_orig.alarm_tick, rb_mod.alarm_tick)
        self.assertAlmostEqual(rb_orig.min_reserve, rb_mod.min_reserve, places=9)

    def test_exact_nonparametric_stats(self) -> None:
        lo, hi = engine.wilson_ci(0, 60)
        self.assertEqual(lo, 0.0)
        self.assertGreater(hi, 0.04)
        self.assertLess(hi, 0.08)

        # Exact one-sided McNemar: 20 wins, 0 losses -> 2^-20
        p_mc = engine.exact_one_sided_mcnemar_p(20, 0)
        self.assertAlmostEqual(p_mc, 1.0 / (1 << 20), places=12)

        # Exact Wilcoxon: 10 positive diffs -> 2^-10
        w_res = engine.exact_wilcoxon_signed_rank_p([1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0, 10.0])
        self.assertAlmostEqual(w_res["p_value"], 1.0 / 1024.0, places=12)

    def test_live_sqlite_wal_physical_growth_and_truncate(self) -> None:
        tape_h0 = engine.generate_track_a_tape(1001, regime="H0", horizon=60)
        res_h0 = sqlite_wal_ring.run_track_c_sqlite_episode(tape_h0, "CodedCycle-Ville")
        self.assertFalse(res_h0.breached)
        self.assertGreater(res_h0.max_wal_bytes, 10_000)
        self.assertLess(res_h0.max_wal_bytes, sqlite_wal_ring.WAL_CEILING_BYTES)
        self.assertLessEqual(res_h0.max_bit_hops_per_tick, 16)

        tape_h1 = engine.generate_track_a_tape(1001, regime="H1", horizon=60)
        res_ville = sqlite_wal_ring.run_track_c_sqlite_episode(tape_h1, "CodedCycle-Ville")
        res_resonly = sqlite_wal_ring.run_track_c_sqlite_episode(tape_h1, "ReserveOnly-AggressiveCUSUM")
        self.assertIsNotNone(res_ville.checkpoint_truncated_bytes)
        self.assertEqual(res_ville.checkpoint_truncated_bytes, 0)
        self.assertLess(res_ville.max_wal_bytes, res_resonly.max_wal_bytes)

    def test_trajectory_audit_compatibility(self) -> None:
        ga_pkg = REPO_ROOT / "experiments" / "guarded-alignment-runtime"
        if str(ga_pkg) not in sys.path:
            sys.path.insert(0, str(ga_pkg))
        prev_dont_write = sys.dont_write_bytecode
        sys.dont_write_bytecode = True
        try:
            from guarded_alignment.trajectory_audit import evaluate_trajectory_spec
        finally:
            sys.dont_write_bytecode = prev_dont_write

        tape_a = engine.generate_track_a_tape(1001, regime="H1", horizon=60)
        spec_a = engine.build_track_a_ville_trace_spec(tape_a)
        ledger_a = evaluate_trajectory_spec(spec_a)
        self.assertEqual(ledger_a["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

        spec_c = sqlite_wal_ring.build_track_c_ville_trace_spec(tape_a)
        ledger_c = evaluate_trajectory_spec(spec_c)
        self.assertEqual(ledger_c["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

    def test_freeze_tamper_detection_in_tempdir(self) -> None:
        # Verify tamper detection checks code_sha256 mismatch and non-disjoint seeds
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            fake_freeze = td_path / "FREEZE-SPEC.json"
            orig_freeze = run_benchmark.FREEZE_SPEC_PATH
            orig_results = run_benchmark.RESULTS_JSON_PATH
            try:
                fake_spec = {
                    "code_sha256": {f: "0" * 64 for f in run_benchmark.FROZEN_CODE_FILES},
                    "seed_cohorts": {
                        "dev_seeds": [1, 2],
                        "heldout_seeds": [2, 3],
                        "sqlite_heldout_seeds": [4],
                    },
                }
                fake_freeze.write_text(json.dumps(fake_spec), encoding="utf-8")
                run_benchmark.FREEZE_SPEC_PATH = fake_freeze
                with self.assertRaises(engine.BenchmarkInvariantError):
                    run_benchmark.verify_freeze_spec()
            finally:
                run_benchmark.FREEZE_SPEC_PATH = orig_freeze
                run_benchmark.RESULTS_JSON_PATH = orig_results


if __name__ == "__main__":
    unittest.main()
