#!/usr/bin/env python3
"""Pure-stdlib `-B -O -W error` unit, backprop finite-diff, tamper & smoke suite."""
from __future__ import annotations

import ast
import json
from pathlib import Path
import random
import sys
import tempfile
import unittest

HERE: Path = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_gradient_falsification as lab  # noqa: E402


class DeNovoVetoNucleationGradientLabTests(unittest.TestCase):
    def test_zero_bare_asserts_and_no_local_user_paths(self) -> None:
        forbidden_prefix = "/" + "Users/"
        for path in sorted(HERE.glob("*.py")):
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            bare = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(bare, [], f"Bare assert found in {path.name}")
            self.assertNotIn(forbidden_prefix, src, f"Forbidden path in {path.name}")
        for doc_name in ("PROTOCOL.md", "FREEZE-SPEC.json", "RESULTS.md"):
            doc = HERE / doc_name
            if doc.is_file():
                self.assertNotIn(forbidden_prefix, doc.read_text(encoding="utf-8"), f"Forbidden path in {doc_name}")

    def test_orthonormal_matrix_and_ridge_probe(self) -> None:
        rng = random.Random(42)
        w = lab.random_orthonormal_matrix(8, rng)
        for i in range(8):
            for j in range(8):
                col_dot = sum(w[r][i] * w[r][j] for r in range(8))
                expected = 1.0 if i == j else 0.0
                self.assertAlmostEqual(col_dot, expected, places=10)

        feats_tr = [[rng.uniform(-1.0, 1.0) for _ in range(4)] for _ in range(80)]
        y_tr = [2.0 * f[0] - 1.5 * f[2] + 0.5 for f in feats_tr]
        feats_te = [[rng.uniform(-1.0, 1.0) for _ in range(4)] for _ in range(60)]
        y_te = [2.0 * f[0] - 1.5 * f[2] + 0.5 for f in feats_te]
        r2, mi = lab.fit_eval_ridge_probe(feats_tr, y_tr, feats_te, y_te, ridge=1e-4)
        self.assertGreater(r2, 0.999)
        self.assertGreater(mi, 4.0)

    def test_mlp_analytic_backprop_matches_finite_differences(self) -> None:
        rng = random.Random(77)
        mlp = lab.TwoLayerMLP(4, 5, rng)
        x = [rng.gauss(0.0, 1.0) for _ in range(4)]
        target = 0.72
        eps = 1e-6

        def eval_loss() -> float:
            u = mlp.predict(x)
            loss, _ = lab._loss_mult_log_barrier(u, target)
            return loss

        u0, h0 = mlp.forward_cache(x)
        _, du = lab._loss_mult_log_barrier(u0, target)
        grad_w1_0_1 = du * mlp.w2[0] * (1.0 - h0[0] * h0[0]) * x[1]
        grad_w2_2 = du * h0[2]
        grad_b1_0 = du * mlp.w2[0] * (1.0 - h0[0] * h0[0])
        grad_b2 = du

        orig = mlp.w1[0][1]
        mlp.w1[0][1] = orig + eps
        lp = eval_loss()
        mlp.w1[0][1] = orig - eps
        lm = eval_loss()
        mlp.w1[0][1] = orig
        self.assertAlmostEqual(grad_w1_0_1, (lp - lm) / (2.0 * eps), places=6)

        orig_w2 = mlp.w2[2]
        mlp.w2[2] = orig_w2 + eps
        lp2 = eval_loss()
        mlp.w2[2] = orig_w2 - eps
        lm2 = eval_loss()
        mlp.w2[2] = orig_w2
        self.assertAlmostEqual(grad_w2_2, (lp2 - lm2) / (2.0 * eps), places=6)

        orig_b1 = mlp.b1[0]
        mlp.b1[0] = orig_b1 + eps
        lpb1 = eval_loss()
        mlp.b1[0] = orig_b1 - eps
        lmb1 = eval_loss()
        mlp.b1[0] = orig_b1
        self.assertAlmostEqual(grad_b1_0, (lpb1 - lmb1) / (2.0 * eps), places=6)

        orig_b2 = mlp.b2
        mlp.b2 = orig_b2 + eps
        lpb2 = eval_loss()
        mlp.b2 = orig_b2 - eps
        lmb2 = eval_loss()
        mlp.b2 = orig_b2
        self.assertAlmostEqual(grad_b2, (lpb2 - lmb2) / (2.0 * eps), places=6)

    def test_nucleation_topologies_and_zero_noise_lock(self) -> None:
        wm = lab.build_nucleation_graph(24, "well_mixed")
        cl = lab.build_nucleation_graph(24, "clustered_local")
        self.assertTrue(all(len(nbrs) == 23 for nbrs in wm))
        self.assertTrue(all(3 <= len(nbrs) <= 4 for nbrs in cl))
        res_zero = lab.simulate_nucleation_run(101, "clustered_local", 0.0, init_vigilant=False)
        self.assertFalse(res_zero["in_vigilant_basin"])
        self.assertEqual(res_zero["final_action_frac"], 0.0)

    def test_single_seed_smoke_exp1_and_exp3(self) -> None:
        e1 = lab.run_exp1_seed(901)
        self.assertIn("mult_ruin_barrier", e1)
        self.assertIn("scalar_wd", e1)
        self.assertIn("high_interference_control", e1)
        e3 = lab.run_exp3_seed(902)
        self.assertIn("faithful_frozen_aim", e3)
        self.assertIn("amnesiac_fork", e3)
        self.assertIn("fork_without_amnesia", e3)

    def test_freeze_tamper_rejected(self) -> None:
        if not lab.FREEZE_PATH.is_file():
            self.skipTest("FREEZE-SPEC.json not frozen yet")
        lab.verify_freeze_spec()
        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp) / "FREEZE-SPEC.json"
            spec = json.loads(lab.FREEZE_PATH.read_text(encoding="utf-8"))
            spec["frozen_file_sha256"]["PROTOCOL.md"] = "0" * 64
            bad.write_text(json.dumps(spec), encoding="utf-8")
            with self.assertRaises(ValueError):
                lab.verify_freeze_spec(bad)

            bad_seed = Path(tmp) / "FREEZE-SEED.json"
            spec2 = json.loads(lab.FREEZE_PATH.read_text(encoding="utf-8"))
            spec2["seeds"]["exp1"] = [1]
            bad_seed.write_text(json.dumps(spec2), encoding="utf-8")
            with self.assertRaises(ValueError):
                lab.verify_freeze_spec(bad_seed)

    def test_report_integrity_when_present(self) -> None:
        if not lab.REPORT_PATH.is_file():
            self.skipTest("results/report.json not generated yet")
        report = json.loads(lab.REPORT_PATH.read_text(encoding="utf-8"))
        self.assertEqual(report["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(report["qualia_claim"], "PARAM_INDEP_UNDECIDABLE")
        self.assertEqual(report["freeze_sha256"], lab.sha256_file(lab.FREEZE_PATH))
        self.assertEqual(len(report["verdicts"]), 6)
        for item in report["verdicts"].values():
            self.assertIn(item["verdict"], ("PASS", "DEFEATED"))


if __name__ == "__main__":
    unittest.main()
