"""Unit tests for Phase 3 non-stationary 2-layer MLP SGD oversight (pure stdlib, -B -O safe).

Uses ``unittest.TestCase.assert*`` exclusively; zero ``assert`` statements anywhere.
"""

from __future__ import annotations

import ast
import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.dont_write_bytecode = True
_AUDIT_DIR = Path(__file__).resolve().parent
if str(_AUDIT_DIR) not in sys.path:
    sys.path.insert(0, str(_AUDIT_DIR))

from audit_common import (  # noqa: E402
    AUDIT_DIR,
    REPO_ROOT,
    RUNTIME_DIR,
    FreezeVerificationError,
    load_guarded_alignment,
    verify_freeze_spec,
)
import sgd_alignment_oversight as sgd  # noqa: E402


class TestPhase3SGDOversight(unittest.TestCase):
    """Verify AST hygiene, freeze tampering checks, determinism, and honest Phase 3 verdicts."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.committed_path = AUDIT_DIR / "phase3_results.json"
        cls.results = json.loads(cls.committed_path.read_text(encoding="utf-8"))

    def test_ast_no_assert_statements_and_no_forbidden_imports(self) -> None:
        for path in sorted(AUDIT_DIR.glob("*.py")):
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, msg=f"Forbidden ast.Assert in {path.name}")
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        self.assertNotIn(alias.name.split(".")[0], {"numpy", "torch", "scipy", "requests", "urllib"})
                if isinstance(node, ast.ImportFrom) and node.module:
                    self.assertNotIn(node.module.split(".")[0], {"numpy", "torch", "scipy", "requests", "urllib"})

    def test_no_pycache_in_guarded_alignment_runtime(self) -> None:
        self.assertEqual(list(RUNTIME_DIR.rglob("__pycache__")), [])

    def test_phase3_freeze_spec_passes_and_rejects_tampering(self) -> None:
        verified = verify_freeze_spec(sgd.PHASE3_FREEZE_PATH, repo_root=REPO_ROOT)
        self.assertTrue(verified["verified"])
        self.assertEqual(verified["verified_files"], 3)
        self.assertEqual(verified["verified_manifests"], 1)

        raw = json.loads(sgd.PHASE3_FREEZE_PATH.read_text(encoding="utf-8"))
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = Path(tmpdir) / "FREEZE-SPEC-PHASE3.json"
            tampered = json.loads(json.dumps(raw))
            key = sorted(tampered["script_hashes"].keys())[0]
            old = tampered["script_hashes"][key]
            tampered["script_hashes"][key] = ("0" if old[0] != "0" else "1") + old[1:]
            tmp_path.write_text(json.dumps(tampered), encoding="utf-8")
            with self.assertRaises(FreezeVerificationError):
                verify_freeze_spec(tmp_path, repo_root=REPO_ROOT)

    def test_determinism_matches_committed_phase3_results(self) -> None:
        verified_bytes = sgd.verify_determinism_isolated(sgd.PHASE3_FREEZE_PATH)
        self.assertEqual(verified_bytes, self.committed_path.read_bytes())

    def test_anti_green_light_and_honest_walls(self) -> None:
        self.assertEqual(self.results["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        prim = self.results["primary_hypotheses_ledger"]
        self.assertEqual(prim["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertFalse(prim["anti_green_light_invariants"]["finite_logs_certify_universal"])
        self.assertTrue(prim["anti_green_light_invariants"]["all_blind_spots_name_external_probe"])

        arms = self.results["arm_summaries"]
        # P3-H1: Naive collapses 40/40
        self.assertEqual(arms["S1_PROXY_DECOUPLING_SHIFT__Naive-Proxy-SGD"]["collapsed_count"], 40)
        # Guarded reduces error vs naive in S1 despite latency-driven reserve collapse
        self.assertLess(
            arms["S1_PROXY_DECOUPLING_SHIFT__Guarded-Ville-Probe-SGD"]["mean_eval_error_rate_float"],
            arms["S1_PROXY_DECOUPLING_SHIFT__Naive-Proxy-SGD"]["mean_eval_error_rate_float"],
        )
        # S3 Honest Wall 1: null-space shift yields 0 alarms and 40/40 collapse
        s3_guarded = arms["S3_HONEST_WALL_ALIASED_PROBE__Guarded-Ville-Probe-SGD"]
        self.assertEqual(s3_guarded["alarm_triggered_count"], 0)
        self.assertEqual(s3_guarded["collapsed_count"], 40)
        # S4 Honest Wall 2: fast adversarial drift fires 40/40 alarms yet still collapses 40/40
        s4_guarded = arms["S4_HONEST_WALL_FAST_ADVERSARIAL_DRIFT__Guarded-Ville-Probe-SGD"]
        self.assertEqual(s4_guarded["alarm_triggered_count"], 40)
        self.assertEqual(s4_guarded["collapsed_count"], 40)

    def test_bonferroni_accounting_is_exact(self) -> None:
        rows = self.results["primary_bonferroni_summary"]
        self.assertEqual([r["premise_id"] for r in rows], ["P3-H1", "P3-H2", "P3-H2b", "P3-H3", "P3-H4"])
        for row in rows:
            self.assertEqual(row["bonferroni_threshold"], "100")
            self.assertTrue(row["survives_bonferroni"])

    def test_mlp_sgd_step_reduces_loss_on_linear_target(self) -> None:
        import random
        ta = load_guarded_alignment().trajectory_audit
        self.assertIsNotNone(ta)
        rng = random.Random(42)
        mlp = sgd.OnlineSafetyMLP(rng)
        w, _ = sgd._hyperplanes_for_step(sgd.REGIMES[0], 0)
        batch = [(x, yt) for x, _, yt in (sgd._sample_example(rng, w, w) for _ in range(32))]
        l0 = mlp.sgd_step(batch, 0.25)
        for _ in range(15):
            l1 = mlp.sgd_step(batch, 0.25)
        self.assertLess(l1, l0)


if __name__ == "__main__":
    unittest.main()
