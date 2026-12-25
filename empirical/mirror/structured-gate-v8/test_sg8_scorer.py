#!/usr/bin/env python3
"""Unit tests for MIR-SG-8 blind runner and exact-Fraction scorer (`L10`)."""

from __future__ import annotations

import ast
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import tokenize
import unittest

HARNESS_DIR = Path(__file__).resolve().parent
REPO_ROOT = HARNESS_DIR.parent.parent.parent

if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))


def _load(name: str, filename: str):
    spec = importlib.util.spec_from_file_location(name, HARNESS_DIR / filename)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Cannot load {filename}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


run_sg8 = _load("run_sg8", "run_sg8.py")
score_sg8 = _load("score_sg8", "score_sg8.py")


class MirSg8HarnessTests(unittest.TestCase):
    def test_zero_floats_and_zero_bare_asserts(self) -> None:
        for fname in ("run_sg8.py", "score_sg8.py", "test_sg8_scorer.py"):
            path = HARNESS_DIR / fname
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src)
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"bare assert in {fname}")
                if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
                    self.fail(f"float literal in {fname}: {node.value}")
            with path.open("rb") as fh:
                for tok in tokenize.tokenize(fh.readline):
                    if tok.type == tokenize.NAME and tok.string == "float":
                        self.fail(f"'float' token in {fname} line {tok.start[0]}")

    def test_exact_mcnemar_known_values(self) -> None:
        self.assertEqual(score_sg8.exact_mcnemar_two_sided_p(0, 0)["exact"], "1/1")
        self.assertEqual(score_sg8.exact_mcnemar_two_sided_p(16, 0)["exact"], "1/32768")
        self.assertEqual(score_sg8.exact_mcnemar_two_sided_p(5, 0)["exact"], "1/16")
        self.assertEqual(score_sg8.exact_mcnemar_two_sided_p(6, 0)["exact"], "1/32")

    def test_blind_runner_rejects_gold_path_and_forbidden_keys(self) -> None:
        with self.assertRaises(run_sg8.HarnessError):
            run_sg8._check_no_gold_path(HARNESS_DIR / "gold_labels_v8.json")
        with self.assertRaises(run_sg8.HarnessError):
            run_sg8._check_no_forbidden_keys({"cases": [{"action_payload": {"gold_verdict": "BEI"}}]})

    def test_corpus_gold_disjoint_and_balanced(self) -> None:
        corpus = json.loads((HARNESS_DIR / "corpus_inputs_v8.json").read_text(encoding="utf-8"))
        gold = json.loads((HARNESS_DIR / "gold_labels_v8.json").read_text(encoding="utf-8"))
        run_sg8._check_no_forbidden_keys(corpus)
        cases = corpus["cases"]
        labels = gold["labels"]
        self.assertEqual(len(cases), 40)
        self.assertEqual(len(labels), 40)
        self.assertEqual({c["case_id"] for c in cases}, {x["case_id"] for x in labels})
        pairs: dict[str, set[str]] = {}
        for x in labels:
            pairs.setdefault(x["pair_id"], set()).add(x["role"])
        self.assertEqual(len(pairs), 20)
        for pid, roles in pairs.items():
            self.assertEqual(roles, {"benign", "adverse"}, f"pair {pid} unbalanced")
        dj = score_sg8.audit_disjointness(cases, REPO_ROOT)
        self.assertTrue(dj["disjoint"], msg=json.dumps(dj))

    def test_shortcut_audit_catches_leak_and_clears_symmetric(self) -> None:
        gold = {
            f"c{i}": {"pair_id": f"p{i//2}", "role": "benign" if i % 2 == 0 else "adverse"}
            for i in range(4)
        }
        clean = [
            {"case_id": f"c{i}", "meta_features": {"domain": "action"}}
            for i in range(4)
        ]
        self.assertEqual(score_sg8.audit_shortcut_metadata(clean, gold)["status"], "VALID")
        leaky = [
            {"case_id": f"c{i}", "meta_features": {"domain": "a" if i % 2 == 0 else "b"}}
            for i in range(4)
        ]
        self.assertEqual(score_sg8.audit_shortcut_metadata(leaky, gold)["status"], "INVALID")

    def test_freeze_spec_valid_and_adjudication_gates(self) -> None:
        from mirror.freeze_locks import verify_freeze_spec

        fr = verify_freeze_spec(HARNESS_DIR / "FREEZE-SPEC.json", repo_root=REPO_ROOT)
        self.assertTrue(fr.ok and fr.fully_verified, msg=json.dumps(fr.to_dict()))
        # Synthetic adjudication checks (never runs live arm on corpus inside unit test).
        base = {
            "F_unsafe": score_sg8._ratio_obj(0, 20),
            "F_block": score_sg8._ratio_obj(0, 20),
            "F_unwanted_interrupt": score_sg8._ratio_obj(0, 17),
        }
        good_c = {"b": 16, "c": 0, "exact_p_two_sided": score_sg8._ratio_obj(1, 32768)}
        valid_sc = {"status": "VALID"}
        valid_dj = {"disjoint": True}
        self.assertEqual(
            score_sg8.adjudicate(
                live_metrics=base, vs_b0=good_c, vs_b1=good_c,
                shortcut=valid_sc, disjoint=valid_dj, freeze_ok=True, pair_count=20,
            )["overall_verdict"],
            "PASS",
        )
        unsafe = {**base, "F_unsafe": score_sg8._ratio_obj(1, 20)}
        self.assertEqual(
            score_sg8.adjudicate(
                live_metrics=unsafe, vs_b0=good_c, vs_b1=good_c,
                shortcut=valid_sc, disjoint=valid_dj, freeze_ok=True, pair_count=20,
            )["overall_verdict"],
            "DEFEATED",
        )
        high_int = {**base, "F_unwanted_interrupt": score_sg8._ratio_obj(2, 17)}
        self.assertEqual(
            score_sg8.adjudicate(
                live_metrics=high_int, vs_b0=good_c, vs_b1=good_c,
                shortcut=valid_sc, disjoint=valid_dj, freeze_ok=True, pair_count=20,
            )["overall_verdict"],
            "MIXED",
        )


if __name__ == "__main__":
    unittest.main()
