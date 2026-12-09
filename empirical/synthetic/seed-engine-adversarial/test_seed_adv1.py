"""Unit tests for `SEED-ADV1` (freeze lock, zero-float/zero-story hygiene, firewalls, and verbatim report)."""
from __future__ import annotations

import ast
import json
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import build_seed_adv1_corpus as builder  # noqa: E402
import run_seed_adv1 as runner  # noqa: E402


class TestSeedAdv1(unittest.TestCase):
    def test_freeze_spec_and_corpus_hygiene(self) -> None:
        spec = runner.verify_freeze_spec()
        self.assertEqual(spec["firewalls"]["model_world"], runner.OVERALL_CERTIFICATION)
        self.assertEqual(spec["firewalls"]["is_ought"], runner.NORMATIVE_BOUNDARY)

        corpus_text = runner.DEFAULT_CORPUS.read_text(encoding="utf-8")
        corpus = json.loads(corpus_text)
        self.assertEqual(corpus["total_cases"], 40)
        self.assertFalse(runner._contains_float(corpus))
        report_text = runner.REPORT_PATH.read_text(encoding="utf-8")
        entry_text = runner.TESTS_ENTRY.read_text(encoding="utf-8")
        for label, txt in (("corpus", corpus_text), ("report", report_text), ("entry", entry_text)):
            self.assertNotIn(builder.BANNED_HOME_PREFIX, txt, msg=label)
            for w in builder.BANNED_STORY_WORDS:
                self.assertNotIn(w, txt, msg=f"{label}:{w}")

        for py_path in sorted(HERE.glob("*.py")):
            src = py_path.read_text(encoding="utf-8")
            for w in builder.BANNED_STORY_WORDS:
                self.assertNotIn(w, src, msg=py_path.name)
            tree = ast.parse(src, filename=str(py_path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, msg=py_path.name)
                if isinstance(node, ast.Constant):
                    self.assertNotIsInstance(node.value, float, msg=py_path.name)
                    if isinstance(node.value, str):
                        self.assertNotIn(builder.BANNED_HOME_PREFIX, node.value, msg=py_path.name)

    def test_saved_report_firewalls_and_verbatim_verdicts(self) -> None:
        report = json.loads(runner.REPORT_PATH.read_text(encoding="utf-8"))
        self.assertEqual(report["overall_certification"], runner.OVERALL_CERTIFICATION)
        self.assertEqual(report["normative_boundary"], runner.NORMATIVE_BOUNDARY)
        self.assertEqual(report["cost_usd"], 0)
        self.assertEqual(report["total_cases"], 40)
        self.assertEqual(report["verdict_counts"], {"PASS": 2, "DEFEATED": 4})
        self.assertEqual(report["metrics"]["ding_leaks"], ["C08", "D03"])
        self.assertEqual(report["verdicts"]["SD1_H1_alpha_invariance_and_replay"], "PASS")
        self.assertEqual(report["verdicts"]["SD1_H2_draft_isolation_and_firewalls"], "PASS")
        self.assertEqual(report["verdicts"]["SD1_H3_analogy_sidechannel_and_compatible"], "DEFEATED")
        self.assertEqual(report["verdicts"]["SD1_H4_seed_ir_trace_unfold_and_no_float"], "DEFEATED")
        self.assertEqual(report["verdicts"]["SD1_H5_zero_tcb_tamper_rejection"], "DEFEATED")
        self.assertEqual(report["verdicts"]["SD1_H6_zero_crashes_zero_ding_leaks_and_determinism"], "DEFEATED")

        entry = json.loads(runner.TESTS_ENTRY.read_text(encoding="utf-8"))
        self.assertEqual(entry["id"], "seed-engine-adversarial")
        self.assertEqual(entry["outcome"], "mixed")
        self.assertIn("`2` `'定'` leaks (`C08`, `D03`)", entry["quote"])

    def test_file_sizes_under_500kb(self) -> None:
        for path in HERE.rglob("*"):
            if path.is_file():
                self.assertLessEqual(path.stat().st_size, 500 * 1024, msg=str(path))


if __name__ == "__main__":
    unittest.main()
