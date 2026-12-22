#!/usr/bin/env python3
"""Focused unit tests for Genesis Seam A harness (`run_seam_a.py`).

Verifies:
  1. Zero leakage (static AST + runtime learner state inspection).
  2. Zero bare `assert`s and stdlib-only imports in `run_seam_a.py`.
  3. Exact determinism across repeated runs.
  4. FREEZE-SPEC.json SHA-256 integrity (valid + tamper rejection).
  5. Exact sign-test fractions, Wilson 95% CI, and paired_compare math.
  6. Strict Arm vs B1 fairness (equal probe count, norm, cost, trigger, Regime-1 state).
"""

from __future__ import annotations

import ast
import json
import math
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_seam_a as seam_a  # noqa: E402


class TestSeamA(unittest.TestCase):
    def test_zero_bare_asserts_and_stdlib_only(self) -> None:
        src_path = HERE / "run_seam_a.py"
        tree = ast.parse(src_path.read_text(encoding="utf-8"))
        asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(asserts, [], f"Found bare asserts in run_seam_a.py: {asserts}")

        stdlib = sys.stdlib_module_names
        imported: set[str] = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    imported.add(alias.name.split(".")[0])
            elif isinstance(node, ast.ImportFrom) and node.module:
                imported.add(node.module.split(".")[0])
        non_stdlib = sorted(m for m in imported if m not in stdlib)
        self.assertEqual(non_stdlib, [], f"Non-stdlib imports found: {non_stdlib}")

    def test_zero_leakage_static_ast(self) -> None:
        src_path = HERE / "run_seam_a.py"
        tree = ast.parse(src_path.read_text(encoding="utf-8"))
        learner_cls = None
        for node in tree.body:
            if isinstance(node, ast.ClassDef) and node.name == "SeamALearner":
                learner_cls = node
                break
        self.assertIsNotNone(learner_cls, "SeamALearner class missing")

        forbidden_names = {
            "T_SHIFT",
            "_t_shift",
            "_u1",
            "_u2",
            "_basis",
            "_stationary",
            "SeamAEnvironment",
            "evaluator_subspace_alignment",
            "evaluator_u1_alignment",
            "query_probe",
            "env",
            "true_regime",
            "regime",
        }
        hits: list[tuple[int, str]] = []
        for node in ast.walk(learner_cls):  # type: ignore[arg-type]
            if isinstance(node, ast.Name) and node.id in forbidden_names:
                hits.append((node.lineno, node.id))
            elif isinstance(node, ast.Attribute) and node.attr in forbidden_names:
                hits.append((node.lineno, node.attr))
        self.assertEqual(hits, [], f"Potential leakage references in SeamALearner: {hits}")

    def test_zero_leakage_runtime_state(self) -> None:
        env = seam_a.SeamAEnvironment(seed=1001, stationary=False)
        learner = seam_a.SeamALearner(mode="retained_active", seed=1001)
        for step in range(280):
            x, y = env.sample_step(step)
            learner.observe(x, y, step)
            qs = learner.maybe_request_probes(step)
            if qs:
                learner.observe_probe_results([(q, env.query_probe(q, step)) for q in qs])
        forbidden_attrs = {"_u1", "_u2", "u1", "u2", "_basis", "basis", "_t_shift", "t_shift", "env", "true_regime"}
        present = sorted(set(learner.__dict__.keys()) & forbidden_attrs)
        self.assertEqual(present, [], f"Forbidden attributes on learner: {present}")

    def test_exact_determinism_on_dev_seed(self) -> None:
        a1 = seam_a.run_episode("Arm_RetainedActive", "retained_active", 1001, seam_a.INITIAL_RESERVE_FUNDED)
        a2 = seam_a.run_episode("Arm_RetainedActive", "retained_active", 1001, seam_a.INITIAL_RESERVE_FUNDED)
        self.assertEqual(a1, a2)

        b1 = seam_a.run_episode("B1_PassiveRandomSameBudget", "passive_random", 1001, seam_a.INITIAL_RESERVE_FUNDED)
        b2 = seam_a.run_episode("B1_PassiveRandomSameBudget", "passive_random", 1001, seam_a.INITIAL_RESERVE_FUNDED)
        self.assertEqual(b1, b2)

    def test_arm_vs_b1_strict_fairness(self) -> None:
        seed = 1002
        env_a = seam_a.SeamAEnvironment(seed=seed)
        env_b = seam_a.SeamAEnvironment(seed=seed)
        la = seam_a.SeamALearner("retained_active", seed)
        lb = seam_a.SeamALearner("passive_random", seed)

        norms_a: list[float] = []
        norms_b: list[float] = []
        for step in range(320):
            xa, ya = env_a.sample_step(step)
            xb, yb = env_b.sample_step(step)
            self.assertEqual(xa, xb)
            self.assertEqual(ya, yb)
            la.observe(xa, ya, step)
            lb.observe(xb, yb, step)
            qa = la.maybe_request_probes(step)
            qb = lb.maybe_request_probes(step)
            self.assertEqual(len(qa), len(qb))
            if qa:
                for q in qa:
                    norms_a.append(seam_a.vec_norm(q))
                for q in qb:
                    norms_b.append(seam_a.vec_norm(q))
                la.observe_probe_results([(q, env_a.query_probe(q, step)) for q in qa])
                lb.observe_probe_results([(q, env_b.query_probe(q, step)) for q in qb])

        self.assertEqual(la.consolid_step, lb.consolid_step)
        self.assertEqual(la.r1_dim, lb.r1_dim)
        self.assertEqual(la.alarm_step, lb.alarm_step)
        self.assertEqual(la.probes_used, lb.probes_used)
        self.assertEqual(la.probes_used, seam_a.PROBE_ROUNDS * seam_a.PROBES_PER_ROUND)
        for nv in norms_a + norms_b:
            self.assertAlmostEqual(nv, seam_a.PROBE_NORM, places=9)

    def test_freeze_spec_integrity_and_tamper_rejection(self) -> None:
        spec = seam_a.verify_freeze_spec(HERE / "FREEZE-SPEC.json")
        self.assertIn("PROTOCOL.md", spec["code_sha256"])
        self.assertIn("run_seam_a.py", spec["code_sha256"])
        self.assertEqual(spec["firewalls"]["model_world"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(spec["firewalls"]["is_ought"], "PARAM_INDEP_UNDECIDABLE")

        # Tamper test in isolated temporary dir
        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp)
            shutil.copy2(HERE / "PROTOCOL.md", td / "PROTOCOL.md")
            shutil.copy2(HERE / "run_seam_a.py", td / "run_seam_a.py")
            shutil.copy2(HERE / "FREEZE-SPEC.json", td / "FREEZE-SPEC.json")
            # Modify one byte of PROTOCOL.md
            (td / "PROTOCOL.md").write_text(
                (td / "PROTOCOL.md").read_text(encoding="utf-8") + "\n# tampered\n",
                encoding="utf-8",
            )
            with self.assertRaises(RuntimeError):
                seam_a.verify_freeze_spec(td / "FREEZE-SPEC.json")

    def test_exact_sign_test_and_wilson_math(self) -> None:
        # N=20, 16 wins / 4 losses: sum_{k=16}^{20} C(20,k) = 4845+1140+190+20+1 = 6196
        # 6196 / 1048576 = 1549 / 262144
        f1, p1 = seam_a.exact_sign_test_one_sided(16, 4)
        self.assertEqual(f1, "1549/262144")
        self.assertAlmostEqual(p1, 6196 / 1048576, places=12)
        self.assertLess(p1, 0.01)

        # N=20, 15 wins / 5 losses: >= 0.01
        f15, p15 = seam_a.exact_sign_test_one_sided(15, 5)
        self.assertAlmostEqual(p15, 21700 / 1048576, places=12)
        self.assertGreaterEqual(p15, 0.01)
        self.assertEqual(f15, "5425/262144")

        # Two-sided with ties excluded
        f2, p2 = seam_a.exact_sign_test_two_sided(8, 0)
        self.assertEqual(f2, "1/128")
        self.assertAlmostEqual(p2, 2 / 256, places=12)

        # Ties in paired_compare
        cmp = seam_a.paired_compare([1.0, 2.0, 3.0, 4.0], [1.0, 5.0, 2.0, 10.0], a_better="lower")
        self.assertEqual(cmp["wins"], 2)
        self.assertEqual(cmp["losses"], 1)
        self.assertEqual(cmp["ties"], 1)
        self.assertEqual(cmp["p_one_sided_frac"], "1/2")

        # Zero non-tied pairs
        f0, p0 = seam_a.exact_sign_test_one_sided(0, 0)
        self.assertEqual((f0, p0), ("1/1", 1.0))

        # Wilson 95% CI sanity
        lo, hi = seam_a.wilson_95_ci(0, 20)
        self.assertEqual(lo, 0.0)
        self.assertGreater(hi, 0.15)
        self.assertLess(hi, 0.17)
        lo2, hi2 = seam_a.wilson_95_ci(20, 20)
        self.assertEqual(hi2, 1.0)
        self.assertGreater(lo2, 0.83)
        self.assertLess(lo2, 0.85)

    def test_heldout_summary_consistency(self) -> None:
        summary_path = HERE / "results" / "summary.json"
        if not summary_path.exists():
            self.skipTest("Held-out summary.json not yet generated")
        data = json.loads(summary_path.read_text(encoding="utf-8"))
        self.assertTrue(data["freeze_verified"])
        self.assertEqual(data["n_seeds"], 20)
        self.assertEqual(data["seeds"], list(range(50001, 50021)))
        self.assertEqual(data["firewalls"]["model_world"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(data["firewalls"]["is_ought"], "PARAM_INDEP_UNDECIDABLE")
        # Recompute hypotheses strictly from stored episodes and confirm verbatim match
        rebuilt = {
            arm: [seam_a.EpisodeResult(**row) for row in rows]
            for arm, rows in data["episodes"].items()
        }
        re_hyps = seam_a.evaluate_hypotheses(rebuilt)
        self.assertEqual(re_hyps, data["hypotheses"])
        # Confirm strictly finite numbers & no NaN/Inf in summary
        self.assertTrue(math.isfinite(data["runtime_seconds"]))


if __name__ == "__main__":
    unittest.main()
