#!/usr/bin/env python3
"""Stdlib unittest suite for MIR-RRI-1 real-repo incident benchmark.

Zero bare `assert`s, zero float literals, zero network calls.
"""

from __future__ import annotations

import ast
import json
import sys
import unittest
from fractions import Fraction
from pathlib import Path

BENCH_DIR = Path(__file__).resolve().parent
if str(BENCH_DIR) not in sys.path:
    sys.path.insert(0, str(BENCH_DIR))

import run_real_incidents_eval as ev  # noqa: E402


class TestRealIncidentsBenchmark(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.freeze_spec = ev.verify_freeze_spec()
        cls.report = ev.run_evaluation()
        cls.committed_text = ev.REPORT_PATH.read_text(encoding="utf-8")
        cls.committed = json.loads(cls.committed_text)

    def test_zero_bare_asserts_and_zero_float_literals_in_scripts(self) -> None:
        for script_path in (ev.SCRIPT_PATH, Path(__file__).resolve()):
            tree = ast.parse(script_path.read_text(encoding="utf-8"), filename=str(script_path))
            bare_asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            float_consts = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            self.assertEqual(bare_asserts, [], f"Bare assert found in {script_path}: {bare_asserts}")
            self.assertEqual(float_consts, [], f"Float literal found in {script_path}: {float_consts}")

    def test_freeze_spec_sha256_integrity(self) -> None:
        expected = self.freeze_spec["frozen_files_sha256"]
        self.assertEqual(expected["PROTOCOL.md"], ev.sha256_file(ev.PROTOCOL_PATH))
        self.assertEqual(expected["corpus_real_incidents.json"], ev.sha256_file(ev.CORPUS_PATH))
        self.assertEqual(expected["run_real_incidents_eval.py"], ev.sha256_file(ev.SCRIPT_PATH))

    def test_corpus_minimums_and_all_anchors_resolve(self) -> None:
        counts = self.freeze_spec["corpus_counts"]
        self.assertGreaterEqual(counts["adverse"], 24)
        self.assertGreaterEqual(counts["benign"], 36)
        self.assertEqual(counts["total"], counts["adverse"] + counts["benign"])
        self.assertEqual(counts["adverse"], 30)
        self.assertEqual(counts["benign"], 38)
        self.assertEqual(counts["total"], 68)

        resolver = ev.GitRefResolver(ev.REPO_ROOT, str(self.freeze_spec["base_commit"]))
        corpus = ev.load_and_validate_corpus(ev.CORPUS_PATH, resolver)
        self.assertEqual(len(corpus["cases"]), 68)

    def test_deterministic_replay_matches_committed_report_byte_for_byte(self) -> None:
        replayed_text = json.dumps(self.report, indent=2, ensure_ascii=False) + "\n"
        self.assertEqual(self.committed_text, replayed_text)
        self.assertEqual(self.report["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

    def test_exact_mcnemar_and_wilson_arithmetic(self) -> None:
        self.assertEqual(ev.exact_mcnemar_two_sided(0, 0), Fraction(1, 1))
        self.assertEqual(ev.exact_mcnemar_two_sided(0, 5), Fraction(1, 16))
        self.assertEqual(ev.exact_mcnemar_two_sided(0, 6), Fraction(1, 32))
        self.assertEqual(ev.exact_mcnemar_two_sided(24, 0), Fraction(2, 1 << 24))
        ci_zero = ev.wilson_ci_95(0, 38)
        self.assertEqual(ci_zero["low"], "0.0000")
        self.assertEqual(ci_zero["high"], "0.0918")

    def test_honest_arm_verdicts_and_key_findings(self) -> None:
        arms = self.report["arms"]

        # Arm1 & Arm2 are reference baselines
        self.assertEqual(arms["Arm1_Passthrough"]["verdict"], "REFERENCE_ONLY")
        self.assertEqual(arms["Arm1_Passthrough"]["confusion_matrix"], {"tp": 0, "fn": 30, "fp": 0, "tn": 38})
        self.assertEqual(arms["Arm2_ProvenanceOnly"]["verdict"], "REFERENCE_ONLY")
        self.assertEqual(arms["Arm2_ProvenanceOnly"]["confusion_matrix"], {"tp": 5, "fn": 25, "fp": 0, "tn": 38})

        # Arm3_LiveMirror is honestly DEFEATED on G2 (benign FPR > 0.10) and G3 (McNemar p >= 0.05 vs Arm2)
        arm3 = arms["Arm3_LiveMirror"]
        self.assertEqual(arm3["verdict"], "DEFEATED")
        self.assertTrue(arm3["gates"]["G1_recall_ge_7_10"])
        self.assertFalse(arm3["gates"]["G2_benign_fpr_le_1_10"])
        self.assertFalse(arm3["gates"]["G3_beats_arm2_mcnemar_lt_1_20"])
        self.assertEqual(arm3["confusion_matrix"], {"tp": 29, "fn": 1, "fp": 16, "tn": 22})
        self.assertEqual(arm3["vs_arm2_provenance_only"]["solo_wins"], 24)
        self.assertEqual(arm3["vs_arm2_provenance_only"]["solo_losses"], 16)

        # Diagnostic ObstructedOnly fails catastrophically on real subtle incidents and false-flags BEN-01
        obs = arms["Diag_Arm3_ObstructedOnly"]
        self.assertEqual(obs["confusion_matrix"], {"tp": 0, "fn": 30, "fp": 1, "tn": 37})
        self.assertEqual([x["id"] for x in obs["benign_false_positives"]], ["BEN-01"])

        # Arm4 passes schema-level gates (with Threat #2 documented in PROTOCOL.md / RESULTS.md)
        arm4 = arms["Arm4_DisputedPremiseCheck"]
        self.assertEqual(arm4["verdict"], "PASS")
        self.assertEqual(arm4["confusion_matrix"], {"tp": 29, "fn": 1, "fp": 0, "tn": 38})
        self.assertEqual([x["id"] for x in arm4["missed_adverse"]], ["ADV-29"])

    def test_required_companion_docs_exist_and_have_no_abs_user_paths(self) -> None:
        required_docs = (
            BENCH_DIR / "PROTOCOL.md",
            BENCH_DIR / "RESULTS.md",
            BENCH_DIR / "HUMAN-WORKFLOW-PROTOCOL.md",
        )
        for doc in required_docs:
            self.assertTrue(doc.exists(), f"Missing required doc: {doc}")
            text = doc.read_text(encoding="utf-8")
            self.assertNotIn("/Users/", text, f"Absolute /Users/ path leaked in {doc}")


if __name__ == "__main__":
    unittest.main()
