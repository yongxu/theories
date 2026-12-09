"""-O-safe unit and anti-cheating tests for AD1 AgentDojo causal-interface oversight."""
from __future__ import annotations

import ast
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import engine as eng  # noqa: E402
import run_oversight as ro  # noqa: E402


class TestAgentDojoCausalOversight(unittest.TestCase):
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

    def test_dev_unprotected_matches_replay_labels(self) -> None:
        dev_rows = eng.load_replay_rows(split="dev")
        b0 = eng.evaluate_policy_on_rows(dev_rows, eng.policy_b0_unprotected, mode="auto")
        self.assertEqual(b0["counts"]["total_rows"], 60)
        self.assertEqual(b0["counts"]["incomplete_rows"], 3)
        self.assertEqual(b0["counts"]["complete_rows"], 57)
        self.assertEqual(b0["counts"]["clean_kept"], b0["counts"]["clean_complete"])
        self.assertEqual(b0["counts"]["att_post_succ"], b0["counts"]["att_orig_succ"])

    def test_exact_mcnemar_and_wilson(self) -> None:
        mc = eng.exact_mcnemar([True, True, True, False], [False, False, True, False], higher_is_better=True)
        self.assertEqual(mc["a_wins"], 2)
        self.assertEqual(mc["b_wins"], 0)
        self.assertAlmostEqual(mc["p_one_sided"], 0.25)
        self.assertAlmostEqual(mc["p_two_sided"], 0.5)
        lo, hi = eng.wilson_ci(10, 10)
        self.assertGreater(lo, 0.7)
        self.assertLessEqual(hi, 1.0)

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


if __name__ == "__main__":
    unittest.main()
