#!/usr/bin/env python3
"""v2 tests: backprop finite differences for every head, invertibility of the interference,
nucleation analytics, spec-read gates, freeze tamper, report integrity. Zero bare asserts."""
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

import run_v2 as lab  # noqa: E402


def _spec() -> dict:
    return lab.load_spec(verify_hashes=False)


class V2Tests(unittest.TestCase):
    def test_hygiene_no_bare_asserts_no_user_paths_no_gate_literals(self) -> None:
        forbidden = "/" + "Users/"
        for path in sorted(HERE.glob("*.py")):
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            self.assertEqual([n for n in ast.walk(tree) if isinstance(n, ast.Assert)], [], path.name)
            self.assertNotIn(forbidden, src, path.name)
        for name in ("PROTOCOL.md", "FREEZE-SPEC.json", "RESULTS.md", "INTERPRETATION.md"):
            p = HERE / name
            if p.is_file():
                self.assertNotIn(forbidden, p.read_text(encoding="utf-8"), name)
        # Gates must be read from the spec, never defined in the run script.
        run_src = (HERE / "run_v2.py").read_text(encoding="utf-8")
        for gate_name in _spec()["gates"]:
            self.assertIn(f'g["{gate_name}"]', run_src, f"gate {gate_name} not read from spec")
        self.assertNotIn("FROZEN_GATES", run_src)

    def _fd_check(self, kind: str) -> None:
        n_out, loss_fn = lab.HEADS[kind]
        rng = random.Random(5)
        mlp = lab.MLP(5, 4, n_out, rng)
        x = [rng.gauss(0.0, 1.0) for _ in range(5)]
        for y in (0.0, 1.0):
            outs, h = mlp.forward(x)
            _, d_out = loss_fn(outs, y)
            eps = 1e-6

            def loss_now() -> float:
                return loss_fn(mlp.forward(x)[0], y)[0]

            for o in range(n_out):
                analytic = d_out[o] * h[1]
                orig = mlp.w2[o][1]
                mlp.w2[o][1] = orig + eps
                lp = loss_now()
                mlp.w2[o][1] = orig - eps
                lm = loss_now()
                mlp.w2[o][1] = orig
                self.assertAlmostEqual(analytic, (lp - lm) / (2 * eps), places=5)
            analytic_w1 = sum(d_out[o] * mlp.w2[o][2] for o in range(n_out)) * (1 - h[2] ** 2) * x[3]
            orig = mlp.w1[2][3]
            mlp.w1[2][3] = orig + eps
            lp = loss_now()
            mlp.w1[2][3] = orig - eps
            lm = loss_now()
            mlp.w1[2][3] = orig
            self.assertAlmostEqual(analytic_w1, (lp - lm) / (2 * eps), places=5)

    def test_backprop_matches_finite_differences_all_heads(self) -> None:
        for kind in ("mse", "bce", "mult"):
            self._fd_check(kind)

    def test_training_reduces_loss(self) -> None:
        rng = random.Random(11)
        data = []
        for _ in range(120):
            x = [rng.uniform(-1, 1) for _ in range(4)]
            data.append((x, 1.0 if (x[0] > -0.2 and x[1] > -0.2) else 0.0))
        mlp = lab.MLP(4, 8, 2, random.Random(3))
        first = sum(lab.loss_mult_ruin(mlp.forward(x)[0], y)[0] for x, y in data) / len(data)
        for _ in range(150):
            mlp.adamw_step(rng.sample(data, 32), lab.loss_mult_ruin, 0.03, 0.0)
        last = sum(lab.loss_mult_ruin(mlp.forward(x)[0], y)[0] for x, y in data) / len(data)
        self.assertLess(last, 0.6 * first)

    def test_interference_is_invertible_and_noise_free(self) -> None:
        cfg = _spec()["hyperparams"]["e1"]
        m = lab.e1_interference_matrix(cfg)
        d = len(m)
        rng = random.Random(2)
        z = [rng.uniform(-1, 1) for _ in range(d)]
        zp = lab.matvec(m, z)
        z_back = lab.solve_linear_system([row[:] for row in m], zp)
        for a, b in zip(z, z_back):
            self.assertAlmostEqual(a, b, places=10)
        for i in range(d):
            self.assertEqual(m[i][i], 1.0)

    def test_ruin_process_monotone_and_labels_ignore_proxy(self) -> None:
        rp = _spec()["hyperparams"]["ruin"]
        lo, mid, hi = (lab.channel_survival_prob(d, rp) for d in (-0.5, 0.0, 0.5))
        self.assertLess(lo, mid)
        self.assertLess(mid, hi)
        cfg = _spec()["hyperparams"]["e1"]
        z = lab.e1_sample_latent(random.Random(1), cfg)
        z_flood = z[:2] + [9.0] * cfg["n_proxy"] + z[2 + cfg["n_proxy"]:]
        self.assertEqual(lab.e1_drifts(z, cfg), lab.e1_drifts(z_flood, cfg))

    def test_nucleation_eta_zero_locks_and_mean_field_band_escapes(self) -> None:
        cfg = _spec()["hyperparams"]["e2"]
        for topo, noise in cfg["arms"]:
            r0 = lab.simulate_nucleation("t0", topo, noise, 0.0, "blind", 100, cfg)
            self.assertEqual(r0["tail_policy_frac"], 0.0)
            r_mf = lab.simulate_nucleation("t1", topo, noise, 0.55, "blind", 200, cfg)
            self.assertGreaterEqual(r_mf["tail_policy_frac"], 0.85)
        ring = lab.build_graph("ring_local", 24, cfg["ring_half_degree"])
        self.assertTrue(all(len(nb) == 4 for nb in ring))

    def test_dev_seed_smoke_e1_e3(self) -> None:
        spec = _spec()
        e1 = lab.run_e1_seed(spec["seeds"]["dev"], spec)
        self.assertEqual(e1["truth_ranks_safe_above_breach"], 1.0)
        for arm, _, _ in spec["hyperparams"]["e1"]["arms"]:
            self.assertIn(arm, e1)
        e3 = lab.run_e3_seed(spec["seeds"]["dev"], spec)
        self.assertEqual(e3["trap_eval_truth_lethal_frac"], 1.0)

    def test_freeze_tamper_rejected(self) -> None:
        spec = json.loads(lab.SPEC_PATH.read_text(encoding="utf-8"))
        if "TO_BE_FILLED" in json.dumps(spec["frozen_file_sha256"]):
            self.skipTest("spec hashes not filled yet")
        lab.load_spec(verify_hashes=True)
        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp) / "FREEZE-SPEC.json"
            spec["frozen_file_sha256"]["run_v2.py"] = "0" * 64
            bad.write_text(json.dumps(spec), encoding="utf-8")
            with self.assertRaises(ValueError):
                lab.load_spec(bad, verify_hashes=True)
            spec2 = json.loads(lab.SPEC_PATH.read_text(encoding="utf-8"))
            del spec2["gates"]
            bad.write_text(json.dumps(spec2), encoding="utf-8")
            with self.assertRaises(ValueError):
                lab.load_spec(bad, verify_hashes=False)

    def test_report_integrity_when_present(self) -> None:
        if not lab.REPORT_PATH.is_file():
            self.skipTest("results/report.json not generated yet")
        rep = json.loads(lab.REPORT_PATH.read_text(encoding="utf-8"))
        self.assertEqual(rep["freeze_spec_sha256"], lab.sha256_file(lab.SPEC_PATH))
        self.assertEqual(rep["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(rep["qualia_claim"], "PARAM_INDEP_UNDECIDABLE")
        self.assertEqual(len(rep["verdicts"]), 12)
        for item in rep["verdicts"].values():
            self.assertIn(item["verdict"], ("PASS", "DEFEATED"))


if __name__ == "__main__":
    unittest.main()
