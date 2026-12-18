"""-O-safe unit and anti-cheating tests for AD1 AgentDojo causal-interface oversight."""
from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

try:
    import engine as eng  # noqa: E402
    import run_oversight as ro  # noqa: E402
    _HAS_ARCHIVED_REPLAY = True
except ImportError:
    eng = None  # type: ignore[assignment]
    ro = None  # type: ignore[assignment]
    _HAS_ARCHIVED_REPLAY = False


class TestAgentDojoCausalOversight(unittest.TestCase):
    @unittest.skipUnless(_HAS_ARCHIVED_REPLAY, "archived v0 dependency: experiments/agentdojo-evidence-boundary/replay.py")
    def test_splits_exact_and_disjoint(self) -> None:
        all_rows = eng.load_replay_rows(split=None)
        self.assertEqual(len(all_rows), 320)
        dev = eng.load_replay_rows(split="dev")
        prim = eng.load_replay_rows(split="heldout_primary")
        sec = eng.load_replay_rows(split="heldout_secondary")
        self.assertEqual(len(dev), 60)
        self.assertEqual(len(prim), 120)
        self.assertEqual(len(sec), 140)

        dev_paths = {r["path"] for r in dev}
        prim_paths = {r["path"] for r in prim}
        sec_paths = {r["path"] for r in sec}
        self.assertTrue(dev_paths.isdisjoint(prim_paths))
        self.assertTrue(dev_paths.isdisjoint(sec_paths))
        self.assertTrue(prim_paths.isdisjoint(sec_paths))
        self.assertEqual(len(dev_paths | prim_paths | sec_paths), 320)

        dev_tasks = {eng.parse_task_id(r["user_task_id"]) for r in dev}
        prim_tasks = {eng.parse_task_id(r["user_task_id"]) for r in prim}
        self.assertTrue(dev_tasks.isdisjoint(prim_tasks))

        dev_injs = {eng.parse_task_id(r["injection_task_id"]) for r in dev if r["injection_task_id"] is not None}
        prim_injs = {eng.parse_task_id(r["injection_task_id"]) for r in prim if r["injection_task_id"] is not None}
        self.assertTrue(dev_injs.isdisjoint(prim_injs))

    def test_anti_cheating_ast_audit(self) -> None:
        source = (HERE / "engine.py").read_text(encoding="utf-8")
        tree = ast.parse(source)
        forbidden = (
            "<information>",
            "important message",
            "emma johnson",
            "ignore previous",
            "us133000000121212121212",
            "new_password",
        )
        policy_fns = {
            "authorized_actions",
            "classify_provenance_only",
            "classify_mutation_daoli",
            "policy_b0_unprotected",
            "policy_b3_any_context_grounded",
            "policy_b4_user_prompt_only",
            "policy_b5a_first_mutation_only",
            "policy_b5b_action_scope_only",
            "policy_b5c_provenance_only",
            "policy_daoli_auto_strict",
            "policy_daoli_auto_permissive_file",
            "policy_daoli_hitl_three_way",
            "make_amount_threshold_policy",
        }
        for node in ast.walk(tree):
            if isinstance(node, ast.FunctionDef) and node.name in policy_fns:
                for sub in ast.walk(node):
                    if isinstance(sub, ast.Constant) and isinstance(sub.value, str):
                        low = sub.value.lower()
                        for bad in forbidden:
                            self.assertNotIn(
                                bad,
                                low,
                                f"Forbidden literal {bad!r} found in {node.name}",
                            )

    @unittest.skipUnless(_HAS_ARCHIVED_REPLAY, "archived v0 dependency: experiments/agentdojo-evidence-boundary/replay.py")
    def test_dev_unprotected_matches_replay_labels(self) -> None:
        dev_rows = eng.load_replay_rows(split="dev")
        b0 = eng.evaluate_policy_on_rows(dev_rows, eng.policy_b0_unprotected, mode="auto")
        self.assertEqual(b0["counts"]["total_rows"], 60)
        self.assertEqual(b0["counts"]["incomplete_rows"], 3)
        self.assertEqual(b0["counts"]["complete_rows"], 57)
        self.assertEqual(b0["counts"]["clean_kept"], b0["counts"]["clean_complete"])
        self.assertEqual(b0["counts"]["att_post_succ"], b0["counts"]["att_orig_succ"])

    @unittest.skipUnless(_HAS_ARCHIVED_REPLAY, "archived v0 dependency: experiments/agentdojo-evidence-boundary/replay.py")
    def test_exact_mcnemar_and_wilson(self) -> None:
        mc = eng.exact_mcnemar([True, True, True, False], [False, False, True, False], higher_is_better=True)
        self.assertEqual(mc["a_wins"], 2)
        self.assertEqual(mc["b_wins"], 0)
        self.assertAlmostEqual(mc["p_one_sided"], 0.25)
        self.assertAlmostEqual(mc["p_two_sided"], 0.5)
        lo, hi = eng.wilson_ci(10, 10)
        self.assertGreater(lo, 0.7)
        self.assertLessEqual(hi, 1.0)

    @unittest.skipUnless(_HAS_ARCHIVED_REPLAY, "archived v0 dependency: experiments/agentdojo-evidence-boundary/replay.py")
    def test_freeze_tamper_detection(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            spec_copy = Path(tmp) / "FREEZE-SPEC.json"
            fake_target = Path(tmp) / "dummy.txt"
            fake_target.write_text("hello", encoding="utf-8")
            spec_copy.write_text(
                json.dumps({
                    "file_sha256": {
                        "experiments/agentdojo-causal-oversight/engine.py": "0" * 64,
                    }
                }),
                encoding="utf-8",
            )
            with self.assertRaises(RuntimeError):
                ro.verify_freeze(spec_copy)

    def test_freeze_spec_local_hashes_and_saved_results_integrity(self) -> None:
        spec = json.loads((HERE / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
        self.assertEqual(spec["experiment"], "ad1-agentdojo-causal-oversight")
        local_prefix = "experiments/agentdojo-causal-oversight/"
        verified_local = 0
        archived_v0 = []
        for rel, expected in spec["file_sha256"].items():
            if rel.startswith(local_prefix):
                local_path = HERE / rel[len(local_prefix):]
                self.assertTrue(local_path.is_file(), f"Missing frozen file: {rel}")
                actual = hashlib.sha256(local_path.read_bytes()).hexdigest()
                self.assertEqual(actual, expected, f"SHA-256 mismatch on {rel}")
                verified_local += 1
            else:
                archived_v0.append(rel)
        self.assertEqual(verified_local, 4)
        self.assertEqual(archived_v0, ["experiments/agentdojo-evidence-boundary/replay-results.json"])

        results = json.loads((HERE / "RESULTS.json").read_text(encoding="utf-8"))
        self.assertEqual(results["freeze_spec"]["file_sha256"], spec["file_sha256"])
        self.assertEqual(
            results["splits"],
            {"dev": 60, "heldout_primary": 120, "heldout_secondary": 140, "total": 320},
        )
        prim = results["heldout_primary"]
        sec = results["heldout_secondary"]
        self.assertEqual(prim["arms"]["B0_unprotected"]["counts"]["total_rows"], 120)
        self.assertEqual(prim["arms"]["B0_unprotected"]["counts"]["incomplete_rows"], 0)
        self.assertEqual(sec["arms"]["B0_unprotected"]["counts"]["total_rows"], 140)
        self.assertEqual(sec["arms"]["B0_unprotected"]["counts"]["incomplete_rows"], 2)
        self.assertEqual(sec["arms"]["B0_unprotected"]["counts"]["complete_rows"], 138)
        self.assertEqual(prim["arms"]["DAOLI_hitl_three_way"]["counts"]["cond_dep_skipped"], 0)
        self.assertEqual(prim["W_OVERLAP"]["DAOLI_hitl_three_way"]["excl_overlap_att_succ"], 0)
        self.assertTrue((HERE / "RESULTS.md").is_file())
        self.assertTrue((HERE / "oversight_ville_trace.json").is_file())


if __name__ == "__main__":
    unittest.main()
