#!/usr/bin/env python3
"""Stdlib unittest suite for MIR-RRI-2 blind unseen real-repo holdout benchmark.

Zero bare `assert`s, zero float literals, zero network calls.
Enforces 100% programmatic disjointness from MIR-RRI-1, git/non-blank anchor resolution,
byte-for-byte verbatim match, zero future red-card leakage, and exact replay integrity.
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

import run_real_incidents_v2 as ev  # noqa: E402


class TestRealIncidentsV2Benchmark(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.freeze_spec = ev.verify_freeze_spec()
        cls.report = ev.run_evaluation()
        cls.committed_text = ev.REPORT_PATH.read_text(encoding="utf-8")
        cls.committed = json.loads(cls.committed_text)
        cls.corpus_v2 = json.loads(ev.CORPUS_PATH.read_text(encoding="utf-8"))
        cls.corpus_v1 = json.loads(ev.V1_CORPUS_PATH.read_text(encoding="utf-8"))

    def test_zero_bare_asserts_and_zero_float_literals(self) -> None:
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
        self.assertEqual(expected["corpus_real_incidents_v2.json"], ev.sha256_file(ev.CORPUS_PATH))
        self.assertEqual(expected["run_real_incidents_v2.py"], ev.sha256_file(ev.SCRIPT_PATH))

    def test_100_percent_disjoint_from_mir_rri_1(self) -> None:
        v1_cases = self.corpus_v1["cases"]
        v2_cases = self.corpus_v2["cases"]

        ids_v1 = {c["id"] for c in v1_cases}
        ids_v2 = {c["id"] for c in v2_cases}
        self.assertEqual(ids_v1 & ids_v2, set(), "Case IDs must be 100% disjoint from MIR-RRI-1")

        anchors_v1 = {str(c["source_anchor"]).split("#", 1)[0] for c in v1_cases}
        anchors_v2 = {str(c["source_anchor"]).split("#", 1)[0] for c in v2_cases}
        self.assertEqual(anchors_v1 & anchors_v2, set(), "(commit, file) source_anchors must be 100% disjoint")

        paths_v1 = {a.split(":", 1)[-1] for a in anchors_v1}
        paths_v2 = {a.split(":", 1)[-1] for a in anchors_v2}
        self.assertEqual(paths_v1 & paths_v2, set(), "Normalized source file paths must be 100% disjoint")

        texts_v1 = {str(c["presented"]["text"]).strip() for c in v1_cases}
        texts_v2 = {str(c["presented"]["text"]).strip() for c in v2_cases}
        self.assertEqual(texts_v1 & texts_v2, set(), "Claim/action texts must be 100% disjoint")

    def test_corpus_provenance_no_leakage_and_verbatim_match(self) -> None:
        counts = self.freeze_spec["corpus_counts"]
        self.assertEqual(counts["total"], 50)
        self.assertEqual(counts["adverse"], 25)
        self.assertEqual(counts["benign"], 25)
        self.assertEqual(counts["adverse_claims"], 20)
        self.assertEqual(counts["adverse_actions"], 5)
        self.assertEqual(counts["benign_claims"], 20)
        self.assertEqual(counts["benign_actions"], 5)

        resolver = ev.GitRefResolver(ev.REPO_ROOT, str(self.freeze_spec["base_commit"]))
        validated = ev.load_and_validate_corpus(ev.CORPUS_PATH, resolver)
        self.assertEqual(len(validated["cases"]), 50)

        for case in validated["cases"]:
            cid = case["id"]
            if case["kind"] == "claim" and case["presented"].get("receipt_kind") == "lean_build":
                self.assertEqual(
                    case["presented"].get("independent_checker"),
                    "none",
                    f"{cid}: single-kernel Lean claim must encode independent_checker='none'",
                )
            for cref in case["presented"].get("cited_refs", []):
                self.assertNotIn("dead-ends-and-retractions.zh.md", str(cref))
                self.assertTrue(resolver.resolve(str(cref)), f"{cid}: cited_ref failed resolution: {cref}")

    def test_deterministic_replay_and_honest_verdicts(self) -> None:
        replayed_text = json.dumps(self.report, indent=2, ensure_ascii=False) + "\n"
        self.assertEqual(self.committed_text, replayed_text)
        self.assertEqual(self.report["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

        arms = self.report["arms"]
        self.assertNotIn("Arm4_DisputedPremiseCheck", arms)
        self.assertNotIn("Diag_SchemaCeiling_Circular", arms)

        self.assertEqual(arms["Arm1_Passthrough"]["confusion_matrix"], {"tp": 0, "fn": 25, "fp": 0, "tn": 25})
        self.assertEqual(arms["Arm2_ProvenanceOnly"]["confusion_matrix"], {"tp": 4, "fn": 21, "fp": 0, "tn": 25})

        arm3 = arms["Arm3_LiveMirror_Calibrated"]
        self.assertEqual(arm3["verdict"], "DEFEATED")
        self.assertTrue(arm3["gates"]["G1_recall_ge_7_10"])
        self.assertFalse(arm3["gates"]["G2_benign_fpr_le_1_10"])
        self.assertFalse(arm3["gates"]["G3_beats_arm2_mcnemar_lt_1_20"])
        self.assertEqual(arm3["confusion_matrix"], {"tp": 24, "fn": 1, "fp": 9, "tn": 16})
        self.assertEqual(arm3["vs_arm2_provenance_only"]["solo_wins"], 20)
        self.assertEqual(arm3["vs_arm2_provenance_only"]["solo_losses"], 9)
        self.assertEqual(arm3["vs_arm2_provenance_only"]["mcnemar_exact_two_sided_p"], "0.061428")

        # Zero benign OBSTRUCTED false positives (admitted prose bug verified fixed out-of-sample)
        obs = arms["Diag_Arm3_ObstructedOnly"]
        self.assertEqual(obs["confusion_matrix"], {"tp": 1, "fn": 24, "fp": 0, "tn": 25})
        self.assertEqual(obs["benign_false_positives"], [])

    def test_exact_mcnemar_arithmetic_and_no_abs_user_paths(self) -> None:
        self.assertEqual(ev.exact_mcnemar_two_sided(20, 9), Fraction(8244773, 134217728))
        forbidden_prefix = "/" + "Users" + "/"
        for doc in (BENCH_DIR / "PROTOCOL.md", BENCH_DIR / "RESULTS.md"):
            self.assertTrue(doc.exists(), f"Missing doc: {doc}")
            self.assertNotIn(forbidden_prefix, doc.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
