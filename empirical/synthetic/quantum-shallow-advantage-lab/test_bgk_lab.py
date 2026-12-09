#!/usr/bin/env python3
"""Unit tests for BGK1 pure-stdlib simulation lab (-O-safe)."""
from __future__ import annotations

import json
import subprocess
import sys
import unittest
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import run_bgk_lab  # noqa: E402


class BGKLabTests(unittest.TestCase):
    def check_true(self, cond: bool, msg: str) -> None:
        if not cond:
            self.fail(msg)

    def test_ghz_256_exact_win_prob_one(self) -> None:
        res = run_bgk_lab.verify_pauli_framed_ghz_256()
        self.check_true(res['cases_tested'] == 256, 'expected 256 cases')
        self.check_true(res['max_prob_error'] < 1e-12, f"unexpected error: {res['max_prob_error']}")

    def test_bell_swap_4qubit_exact(self) -> None:
        res = run_bgk_lab.verify_bell_swap_4qubit()
        self.check_true(res['cases_tested'] == 64, 'expected 64 cases')
        self.check_true(res['max_error'] < 1e-12, f"unexpected error: {res['max_error']}")

    def test_hub_fusion_6qubit_exact(self) -> None:
        res = run_bgk_lab.verify_hub_fusion_6qubit()
        self.check_true(res['cases_tested'] == 512, 'expected 512 cases')
        self.check_true(res['max_error'] < 1e-12, f"unexpected error: {res['max_error']}")

    def test_grid_depth5_win_rate_100pct(self) -> None:
        res = run_bgk_lab.verify_grid_sizes()
        for L in ('4', '5', '6', '8'):
            self.check_true(res[L]['win_rate'] == 1.0, f'L={L} did not reach 1.0')
        self.check_true(res['4']['instances'] == 2304, 'expected 2304 exhaustive L=4 instances')

    def test_classical_local_ghz_ceiling_75pct(self) -> None:
        res = run_bgk_lab.verify_classical_local_ghz_ceiling()
        self.check_true(res['max_wins_of_4'] == 3, 'expected local GHZ ceiling 3/4')

    def test_y_graph_depth0_cheat_wins_100pct(self) -> None:
        res = run_bgk_lab.verify_y_graph_depth0_nonisolated_counterexample()
        self.check_true(res['promise_wins_of_4'] == 4, 'expected Y-graph cheat 4/4')

    def test_asymptotic_bound_converges_to_three_quarters(self) -> None:
        b = run_bgk_lab.classical_asymptotic_bound(5000, 2, 2)
        self.check_true(b < 0.76, f'expected bound < 0.76 at L=5000, K=2, d=2, got {b}')

    def test_cli_json_output(self) -> None:
        proc = subprocess.run([sys.executable, '-B', '-O', str(HERE / 'run_bgk_lab.py')],
                              capture_output=True, text=True)
        self.check_true(proc.returncode == 0, proc.stderr)
        data = json.loads(proc.stdout)
        self.check_true(data['classical_local_ghz_ceiling']['ceiling'] == 0.75, 'unexpected ceiling')


if __name__ == '__main__':
    unittest.main()
