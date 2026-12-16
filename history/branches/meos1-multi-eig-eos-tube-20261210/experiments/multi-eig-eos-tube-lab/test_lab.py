#!/usr/bin/env python3
"""Pure Python stdlib unit & integration tests for `experiments/multi-eig-eos-tube-lab`.

Safe under `python3 -B -O -W error` without third-party dependencies.
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import random
import subprocess
import sys
import unittest

sys.dont_write_bytecode = True
HERE: Path = Path(__file__).resolve().parent
REPO_ROOT: Path = HERE.parents[1]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import models  # noqa: E402
import score_lab  # noqa: E402


class MultiEigEoSTubeLabTests(unittest.TestCase):
    def test_track_a_deterministic_theorems(self) -> None:
        r = models.run_track_a_trial(4242)
        self.assertLessEqual(r["a1_lcp_res"], 1e-9)
        self.assertLessEqual(r["a1_dual_neg"], 1e-9)
        self.assertLessEqual(r["a1_proj_viol"], 1e-9)
        self.assertLess(r["a1_suppressed_max_ratio"], 1e-6)
        self.assertLessEqual(r["a2_max_id_err"], 1e-11)
        self.assertGreater(r["a2_min_dv"], 0.0)
        self.assertTrue(r["a3_mono_contract_ok"])
        self.assertLess(r["a3_contraction_ratio"], 1e-6)
        self.assertTrue(r["a3_iss_u_ok"])
        self.assertLessEqual(r["a3_iss_max_W"], r["a3_R"])
        self.assertLess(r["a4_slice1d_ratio"], 1e-4)
        self.assertTrue(r["a4_mono_grow_in_tube"])
        self.assertGreater(r["a4_esc_step"], 0)

    def test_pure_mlp_grad_matches_finite_diff(self) -> None:
        rng = random.Random(7)
        X = [[rng.gauss(0.0, 1.0) for _ in range(3)] for _ in range(5)]
        Y = [[rng.gauss(0.0, 1.0) for _ in range(2)] for _ in range(5)]
        for act_name in ("tanh", "gelu"):
            W = [
                [[rng.gauss(0.0, 0.5) for _ in range(3)] for _ in range(4)],
                [[rng.gauss(0.0, 0.5) for _ in range(4)] for _ in range(2)],
            ]
            B = [[rng.gauss(0.0, 0.1) for _ in range(4)], [rng.gauss(0.0, 0.1) for _ in range(2)]]
            loss0, gw, gb = models.mlp_loss_grad_pure(X, Y, W, B, act_name)
            self.assertGreater(loss0, 0.0)
            eps = 1e-6
            # Spot check two weight entries and two bias entries against central difference
            for l, i, j in ((0, 1, 2), (1, 0, 3)):
                Wp = [[row[:] for row in mat] for mat in W]
                Wm = [[row[:] for row in mat] for mat in W]
                Wp[l][i][j] += eps
                Wm[l][i][j] -= eps
                lp, _, _ = models.mlp_loss_grad_pure(X, Y, Wp, B, act_name)
                lm, _, _ = models.mlp_loss_grad_pure(X, Y, Wm, B, act_name)
                fd = (lp - lm) / (2.0 * eps)
                self.assertAlmostEqual(gw[l][i][j], fd, places=7)
            for l, i in ((0, 2), (1, 1)):
                Bp = [row[:] for row in B]
                Bm = [row[:] for row in B]
                Bp[l][i] += eps
                Bm[l][i] -= eps
                lp, _, _ = models.mlp_loss_grad_pure(X, Y, W, Bp, act_name)
                lm, _, _ = models.mlp_loss_grad_pure(X, Y, W, Bm, act_name)
                fd = (lp - lm) / (2.0 * eps)
                self.assertAlmostEqual(gb[l][i], fd, places=7)

    def test_freeze_heldout_results_and_daoli_ledger(self) -> None:
        freeze_info = score_lab.verify_freeze_spec(score_lab.FREEZE_PATH, HERE)
        self.assertTrue(freeze_info["verified"])
        self.assertTrue(score_lab.HELDOUT_PATH.is_file())
        payload = json.loads(score_lab.HELDOUT_PATH.read_text(encoding="utf-8"))
        self.assertEqual(payload["freeze_spec_sha256"], freeze_info["freeze_spec_sha256"])
        self.assertEqual(len(payload["trials"]), 12)
        scored = score_lab.score_trials(payload["trials"])
        self.assertEqual(scored["n_verified"] + scored["n_defeated"], 7)

        ledger_path = score_lab.RESULTS_DIR / "daoli_trajectory_ledger.json"
        self.assertTrue(ledger_path.is_file())
        ledger = json.loads(ledger_path.read_text(encoding="utf-8"))
        self.assertEqual(ledger["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

        # Verify tools/daoli.py audit-trajectory directly on emitted spec
        spec_path = score_lab.RESULTS_DIR / "daoli_trajectory_spec.json"
        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(score_lab.DAOLI_CLI), "audit-trajectory", "--json", str(spec_path)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr or proc.stdout)

        # Verify TESTS_ENTRY.json parity
        te_path = HERE / "TESTS_ENTRY.json"
        self.assertTrue(te_path.is_file())
        te = json.loads(te_path.read_text(encoding="utf-8"))
        self.assertEqual(te["id"], "multi-eig-eos-tube-lab-v1")


if __name__ == "__main__":
    unittest.main(verbosity=2)
