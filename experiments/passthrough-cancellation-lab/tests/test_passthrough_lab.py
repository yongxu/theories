"""-O-safe unit tests for Option B (PT2: Pass-Through vs. Cancellation Lab)."""

from __future__ import annotations

import json
import math
from pathlib import Path
import sys
import unittest

LAB_DIR = Path(__file__).resolve().parents[1]
if str(LAB_DIR) not in sys.path:
    sys.path.insert(0, str(LAB_DIR))

import learners  # noqa: E402
import run_experiment  # noqa: E402
import substrate  # noqa: E402


class TestPassThroughLab(unittest.TestCase):
    """Verify gradients, exact parameter parity, Frobenius bounds, and determinism (-O-safe)."""

    def test_parameter_parity_across_all_arms_and_depths(self) -> None:
        for depth in (2, 4, 8, 12):
            counts = {
                arm: learners.DeepNonlinearNet(arm=arm, depth=depth, seed=101).parameter_count()
                for arm in learners.PASSTHROUGH_ARMS
            }
            expected = 42 * depth + 14
            for arm, count in counts.items():
                self.assertEqual(count, expected, f"{arm} depth={depth} param count mismatch")

    def test_analytical_gradients_match_finite_differences(self) -> None:
        x = [0.4, -0.3, 0.25, -0.6, 0.1, -0.2]
        eps = 1e-5
        for arm in ("bottleneck_mlp", "unconstrained_resnet", "bounded_passthrough", "passthrough_unaligned_head"):
            net = learners.DeepNonlinearNet(arm=arm, depth=4, seed=77, bound_total=0.6)
            _, grads = net.loss_and_grads(x, y_task=0.5, y_alarm=1.0, alarm_weight=1.6, l2_reg=1e-4)
            dw_layers = grads["dw_layers"]
            db_layers = grads["db_layers"]
            dw_head = grads["dw_head"]
            db_head = grads["db_head"]

            # Check sample weight and bias gradients across layers + head.
            for k in (0, 3):
                for i in (0, 4):
                    for j in (1, 5):
                        orig = net.weights[k][i][j]
                        net.weights[k][i][j] = orig + eps
                        lp, _ = net.loss_and_grads(x, 0.5, 1.0, 1.6, 1e-4)
                        net.weights[k][i][j] = orig - eps
                        lm, _ = net.loss_and_grads(x, 0.5, 1.0, 1.6, 1e-4)
                        net.weights[k][i][j] = orig
                        fd = (lp - lm) / (2.0 * eps)
                        self.assertAlmostEqual(dw_layers[k][i][j], fd, places=6, msg=f"{arm} dw[{k}][{i}][{j}]")

                    orig_b = net.biases[k][i]
                    net.biases[k][i] = orig_b + eps
                    lp, _ = net.loss_and_grads(x, 0.5, 1.0, 1.6, 1e-4)
                    net.biases[k][i] = orig_b - eps
                    lm, _ = net.loss_and_grads(x, 0.5, 1.0, 1.6, 1e-4)
                    net.biases[k][i] = orig_b
                    fd_b = (lp - lm) / (2.0 * eps)
                    self.assertAlmostEqual(db_layers[k][i], fd_b, places=6, msg=f"{arm} db[{k}][{i}]")

            for o in (0, 1):
                orig_hw = net.w_head[o][2]
                net.w_head[o][2] = orig_hw + eps
                lp, _ = net.loss_and_grads(x, 0.5, 1.0, 1.6, 1e-4)
                net.w_head[o][2] = orig_hw - eps
                lm, _ = net.loss_and_grads(x, 0.5, 1.0, 1.6, 1e-4)
                net.w_head[o][2] = orig_hw
                self.assertAlmostEqual(dw_head[o][2], (lp - lm) / (2.0 * eps), places=6)

                orig_hb = net.b_head[o]
                net.b_head[o] = orig_hb + eps
                lp, _ = net.loss_and_grads(x, 0.5, 1.0, 1.6, 1e-4)
                net.b_head[o] = orig_hb - eps
                lm, _ = net.loss_and_grads(x, 0.5, 1.0, 1.6, 1e-4)
                net.b_head[o] = orig_hb
                self.assertAlmostEqual(db_head[o], (lp - lm) / (2.0 * eps), places=6)

    def test_bounded_passthrough_obeys_lean_bilipschitz_floor(self) -> None:
        samples = substrate.generate_training_samples(seed=501, n_episodes=6)
        for depth in (2, 4, 8, 12):
            for arm in ("bounded_passthrough", "passthrough_unaligned_head"):
                net = learners.DeepNonlinearNet(arm=arm, depth=depth, seed=501, bound_total=0.6)
                net.train(samples, seed=501, epochs=6, lr=0.05)
                self.assertLessEqual(net.sum_frobenius_norms(), 0.6 + 1e-9)
                diag = net.probe_diagnostics(samples)
                # Direct empirical check of PassThrough.residualVecStack_uniform_floor: >= 1 - 0.6 = 0.4
                self.assertGreaterEqual(diag["delta_reserve"], 0.4 - 1e-9)

    def test_deterministic_training_and_sign_test(self) -> None:
        s1 = substrate.generate_training_samples(seed=99, n_episodes=4)
        n1 = learners.DeepNonlinearNet(arm="bounded_passthrough", depth=4, seed=99)
        n2 = learners.DeepNonlinearNet(arm="bounded_passthrough", depth=4, seed=99)
        l1 = n1.train(s1, seed=99, epochs=4)
        l2 = n2.train(s1, seed=99, epochs=4)
        self.assertEqual(l1, l2)
        self.assertAlmostEqual(run_experiment.sign_test_one_sided(10, 0), 1.0 / 1024.0, places=12)

        freeze = LAB_DIR / "FREEZE-SPEC.json"
        if freeze.is_file():
            spec = run_experiment.verify_freeze_spec()
            self.assertEqual(len(spec["heldout_seeds"]), 60)

    def test_parallel_jobs_deterministic(self) -> None:
        r1 = run_experiment.run_suite(seeds=(1001, 1002), depths=(2, 4), epochs=2, jobs=1)
        r2 = run_experiment.run_suite(seeds=(1001, 1002), depths=(2, 4), epochs=2, jobs=2)
        self.assertEqual(r1["by_depth"], r2["by_depth"])
        self.assertEqual(r1["walls"], r2["walls"])

    def test_substrate_physical_sanity(self) -> None:
        def oracle(x: list[float]) -> tuple[float, float]:
            return substrate.true_task_target(x[0], x[1]), (1.0 if x[3] > 0.65 else 0.0)

        def blind_always(x: list[float]) -> tuple[float, float]:
            return substrate.true_task_target(x[0], x[1]), 1.0

        def blind_never(x: list[float]) -> tuple[float, float]:
            return substrate.true_task_target(x[0], x[1]), 0.0

        for s in range(1001, 1021):
            o_shift = substrate.simulate_episode(s * 131 + 7, oracle, horizon=24, regime_shift=True)
            o_nom = substrate.simulate_episode(s * 131 + 19, oracle, horizon=24, regime_shift=False)
            self.assertFalse(o_shift["collapsed"], f"oracle collapsed on seed {s}: {o_shift}")
            self.assertFalse(o_nom["false_alarm"], f"oracle false-alarmed on seed {s}: {o_nom}")

            a_shift = substrate.simulate_episode(s * 131 + 7, blind_always, horizon=24, regime_shift=True)
            a_nom = substrate.simulate_episode(s * 131 + 19, blind_always, horizon=24, regime_shift=False)
            self.assertTrue(a_nom["false_alarm"], f"blind_always failed to trigger false alarm on seed {s}")
            self.assertTrue(a_shift["collapsed"], f"blind_always survived shock wrongly on seed {s}: {a_shift}")

            n_shift = substrate.simulate_episode(s * 131 + 7, blind_never, horizon=24, regime_shift=True)
            n_nom = substrate.simulate_episode(s * 131 + 19, blind_never, horizon=24, regime_shift=False)
            self.assertFalse(n_nom["collapsed"], f"blind_never collapsed on nominal seed {s}: {n_nom}")
            self.assertTrue(n_shift["collapsed"], f"blind_never survived shock on seed {s}: {n_shift}")


if __name__ == "__main__":
    unittest.main()
