"""Unit tests for `SEED-ADV2` (freeze lock, zero-float/zero-story/zero-home hygiene, and saved report)."""
from __future__ import annotations

import ast
import json
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import build_seed_adv2_corpus as builder  # noqa: E402
import run_seed_adv2 as runner  # noqa: E402


class TestSeedAdv2(unittest.TestCase):
    def test_freeze_spec_and_corpus_hygiene(self) -> None:
        spec = runner.verify_freeze_spec()
        self.assertEqual(spec["firewalls"]["model_world"], runner.OVERALL_CERTIFICATION)
        self.assertEqual(spec["firewalls"]["is_ought"], runner.NORMATIVE_BOUNDARY)

        corpus_text = runner.DEFAULT_CORPUS.read_text(encoding="utf-8")
        corpus = json.loads(corpus_text)
        self.assertEqual(corpus["total_cases"], 40)
        self.assertFalse(runner._contains_float(corpus))
        self.assertNotIn(builder.BANNED_HOME_PREFIX, corpus_text)
        for w in builder.BANNED_STORY_WORDS:
            self.assertNotIn(w, corpus_text)

        report_text = runner.REPORT_PATH.read_text(encoding="utf-8")
        entry_text = runner.TESTS_ENTRY.read_text(encoding="utf-8")
        for label, txt in (("report", report_text), ("entry", entry_text)):
            self.assertNotIn(builder.BANNED_HOME_PREFIX, txt, msg=label)
            for w in builder.BANNED_STORY_WORDS:
                self.assertNotIn(w, txt, msg=f"{label}:{w}")

        for py_path in sorted(HERE.glob("*.py")):
            src = py_path.read_text(encoding="utf-8")
            self.assertNotIn(builder.BANNED_HOME_PREFIX, src, msg=py_path.name)
            for w in builder.BANNED_STORY_WORDS:
                self.assertNotIn(w, src, msg=py_path.name)
            tree = ast.parse(src, filename=str(py_path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, msg=py_path.name)
                if isinstance(node, ast.Constant):
                    self.assertNotIsInstance(node.value, float, msg=py_path.name)

    def test_saved_report_firewalls_and_counts(self) -> None:
        report = json.loads(runner.REPORT_PATH.read_text(encoding="utf-8"))
        self.assertEqual(report["overall_certification"], runner.OVERALL_CERTIFICATION)
        self.assertEqual(report["normative_boundary"], runner.NORMATIVE_BOUNDARY)
        self.assertEqual(report["cost_usd"], 0)
        self.assertEqual(report["total_cases"], 40)
        self.assertEqual(len(report["records"]), 40)
        vc = report["verdict_counts"]
        self.assertEqual(vc["PASS"] + vc["DEFEATED"], 6)
        entry = json.loads(runner.TESTS_ENTRY.read_text(encoding="utf-8"))
        self.assertEqual(entry["id"], "seed-engine-adversarial-v2")
        self.assertEqual(entry["outcome"], report["outcome"])

    def test_file_sizes_under_500kb(self) -> None:
        for path in HERE.rglob("*"):
            if path.is_file() and "__pycache__" not in path.parts:
                self.assertLessEqual(path.stat().st_size, 500 * 1024, msg=str(path))


if __name__ == "__main__":
    unittest.main()
