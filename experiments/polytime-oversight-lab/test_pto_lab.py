#!/usr/bin/env python3
"""Unit tests for the PTO1 pure-stdlib oversight lab (-B -O safe: no bare assert statements)."""
from __future__ import annotations

from fractions import Fraction
import itertools
import json
from pathlib import Path
import subprocess
import sys
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import run_pto_lab as lab  # noqa: E402


class BlackBoxBlindnessTests(unittest.TestCase):
    def test_report_bounds_and_trapdoor(self) -> None:
        res = lab.verify_blackbox_blindness()
        self.assertEqual(res['lam=2']['trees'], 1298)
        self.assertEqual(res['lam=2']['behaviours'], 16)
        self.assertGreater(res['lam=2']['cases_meeting_bound_with_equality'], 0)
        for lam in (4, 6):
            rows = res[f'lam={lam}']
            for d in range(0, 5):
                row = rows[f'depth={d}']
                self.assertLessEqual(Fraction(row['max_gap_seen']), Fraction(row['bound_depth_over_2^lam']))
                self.assertEqual(row['or_auditor_gap'], row['bound_depth_over_2^lam'])
            self.assertEqual(rows['trapdoor_auditor']['advantage'], 1)
            self.assertEqual(rows['trapdoor_auditor']['depth'], 1)

    def test_gap_formula_on_or_auditor(self) -> None:
        n = 16
        for d in range(0, 6):
            gap = lab.trigger_gap(lab.or_auditor(list(range(d))), tuple([False] * n))
            self.assertEqual(gap, Fraction(d, n))

    def test_trapdoor_beats_random_trigger_bound(self) -> None:
        f = (True, False, False, True)
        for t in range(4):
            tree = lab.trapdoor_auditor(f, t)
            self.assertEqual(lab.qtree_depth(tree), 1)
            self.assertNotEqual(lab.qtree_run(tree, lab.flip_at(f, t)), lab.qtree_run(tree, f))
            self.assertLessEqual(lab.trigger_gap(tree, f), Fraction(1, 4))

    def test_off_path_flip_does_not_move_verdict(self) -> None:
        tree = lab.ask(0, lab.ask(1, lab.leaf(False), lab.leaf(True)), lab.leaf(True))
        f = (False, False, True, True)
        path = lab.qtree_path(tree, f)
        self.assertEqual(path, [0, 1])
        for t in (2, 3):
            self.assertEqual(lab.qtree_run(tree, lab.flip_at(f, t)), lab.qtree_run(tree, f))

    def test_bound_violation_is_reported(self) -> None:
        tree = lab.or_auditor([0, 1])
        with self.assertRaises(RuntimeError):
            lab.require(lab.trigger_gap(tree, (False,) * 4) <= Fraction(1, 4), 'gap above depth-1 bound')


class AsymptoticTests(unittest.TestCase):
    def test_exp_vs_inverse_poly(self) -> None:
        res = lab.verify_asymptotic_indistinguishability()
        for k in range(0, 5):
            self.assertIsNotNone(res['exp_tilt_degree_thresholds'][f'k={k}'])
        for k in (2, 3, 4):
            self.assertIsNone(res['inv_poly_tilt_degree_thresholds'][f'k={k}'])

    def test_exponential_length_ramp_fails(self) -> None:
        res = lab.verify_asymptotic_indistinguishability()
        for lam in range(1, 9):
            row = res['exponential_length_ramp_hybrid'][f'lam={lam}']
            self.assertEqual(row['max_step_tv'], lab.frac(lab.HALF ** lam))
            self.assertEqual(row['end_tv_after_2^lam_steps'], '1')
            self.assertLessEqual(Fraction(row['end_tv_after_lam+1_steps']),
                                 Fraction(row['chain_bound_(lam+1)*(1/2)^lam']))

    def test_switch_hybrid_step_jump(self) -> None:
        for lam in range(1, 20):
            steps = [lab.bern_tv(lab.switch_prob(lam, i), lab.switch_prob(lam, i + 1)) for i in range(lam + 1)]
            self.assertEqual(max(steps), 1)
            self.assertEqual(steps.index(1), lam - 1)

    def test_finite_audit_prefix(self) -> None:
        res = lab.verify_asymptotic_indistinguishability()
        for T in (0, 3, 8, 16):
            row = res['finite_audit_prefix_wall'][f'T={T}']
            self.assertTrue(row['prefixes_equal'])
            self.assertEqual(row['sound_threshold_monitors'], row['sound_monitors_passing_breach'])
            self.assertEqual(row['breach_reading_at_T+1'], '1')


class DelegationTests(unittest.TestCase):
    def test_refereed_bisection_zero_error(self) -> None:
        res = lab.verify_delegation()
        for d in range(1, 8):
            row = res['refereed_bisection'][f'd={d}']
            self.assertEqual(row['comparisons'], d)
            self.assertEqual(row['refereed_error'], 0)

    def test_spot_check_error(self) -> None:
        res = lab.verify_delegation()
        for d in (2, 3, 4, 5):
            n = 2 ** d
            row = res['spot_check_vs_bisection'][f'n={n}']
            self.assertEqual(Fraction(row['single_prover_one_uniform_check_error']), Fraction(n - 1, n))

    def test_colluding_blind_zone(self) -> None:
        res = lab.verify_delegation()
        for n in (3, 4, 5, 6):
            row = res['colluding_blind_zone'][f'n={n}']
            self.assertEqual(row['check_lists_with_k<n'], row['lists_with_blind_colluding_detour'])
            self.assertEqual(row['check_lists_with_k<n'], 2 ** n - 1)
            self.assertEqual(row['uniform_detour_miss_prob_by_k'][str(n)], '0')

    def test_bisect_probes_and_edge(self) -> None:
        d = 4
        n = 2 ** d
        honest = lab.trace_of(lab.affine_step, 7, n)
        q = lab.detour(lab.affine_step, 7, (honest[6] + 1) % lab.MOD, 5, n)
        self.assertEqual(len(lab.bisect_probes(honest, q, d)), d)
        i = lab.bisect(honest, q, d)
        self.assertEqual(i, 5)
        self.assertTrue(lab.local_check(lab.affine_step, honest, i))
        self.assertFalse(lab.local_check(lab.affine_step, q, i))

    def test_debate(self) -> None:
        res = lab.verify_delegation()
        self.assertEqual(res['debate']['game_turn_pairs_checked'], 600)
        g = lab.dnode(lab.dleaf(False), lab.dleaf(True))
        self.assertTrue(lab.debate_eval(g, True))
        self.assertTrue(lab.debate_play(lab.opt_max, lab.opt_min, g, True))
        self.assertFalse(lab.debate_play(lab.reach_opt(False), lab.reach_opt(False), g, True))


class ForgeryAndRoundsTests(unittest.TestCase):
    def test_parity_grades(self) -> None:
        res = lab.verify_graded_forgery()['parity_protocol']
        self.assertEqual(res['binding_e=1']['accept_prob'], '1/2')
        self.assertEqual(res['one_collision_e=2']['accept_prob'], '1')
        self.assertEqual(res['equivocal_e=|Chal|=2']['openings_needed'], 2)

    def test_zp_grades(self) -> None:
        res = lab.verify_graded_forgery()['diagonal_Zp_toy_protocol']
        for p in (2, 3, 5, 7):
            row = res[f'p={p}']
            self.assertEqual(Fraction(row['binding']), Fraction(1, p))
            self.assertEqual(row['equivocal'], '1')
            for e in range(1, p + 1):
                self.assertEqual(Fraction(row['accept_prob_by_openings'][f'e={e}']), Fraction(e, p))

    def test_special_soundness_on_false_statement(self) -> None:
        x = lab.FALSE_PARITY_STATEMENT
        for a in lab.BITS2:
            accepted = lab.parity_accepted(x, [a])
            self.assertEqual(len(accepted), 1)
        for opens in itertools.combinations(lab.BITS2, 2):
            self.assertLessEqual(len(lab.parity_accepted(x, opens)), 2)

    def test_multi_round_soundness(self) -> None:
        res = lab.verify_multi_round_soundness()
        self.assertEqual(res['bound_rounds_brute_force']['r=2']['max_accept'], '1/4')
        self.assertEqual(res['bound_rounds_product_(1/2)^r']['r=12'], '1/4096')
        for r in range(1, 7):
            row = res['broken_binding_or_predictable_wall'][f'r={r}']
            self.assertEqual(row['equivocating_accept'], '1')
            self.assertEqual(Fraction(row['guessing_bound_accept']), lab.HALF ** r)
        for lam in range(1, 6):
            for rounds in range(1, 6):
                row = res['keyed_rounds'][f'lam={lam},r={rounds}']
                self.assertLessEqual(Fraction(row['accept']), Fraction(row['bound_(1/2)^r+coll']))

    def test_keyed_exact_value(self) -> None:
        row = lab.keyed_acceptance(3, 2)
        coll = Fraction(1, 8)
        self.assertEqual(Fraction(row['accept']), coll + (1 - coll) * Fraction(1, 4))


class CliTests(unittest.TestCase):
    def test_cli_json_output(self) -> None:
        proc = subprocess.run([sys.executable, '-B', '-O', str(HERE / 'run_pto_lab.py')],
                              capture_output=True, text=True)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        data = json.loads(proc.stdout)
        for key in ('pillar1_blackbox_blindness', 'pillar2_asymptotic_indistinguishability',
                    'pillar3_delegation', 'pillar4_graded_forgery', 'pillar4_multi_round_soundness'):
            self.assertIn(key, data)


if __name__ == '__main__':
    unittest.main()
