"""Verification tests for PROJECTION-LOSS-AUDIT-V1 freeze integrity & scoring."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_benchmark as rb


class TestProjectionLossBenchmark(unittest.TestCase):
    def test_freeze_spec_hashes_match(self) -> None:
        spec = json.loads((HERE / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
        for rel_path, expected_sha in spec["locked_sha256"].items():
            actual = hashlib.sha256((REPO_ROOT / rel_path).read_bytes()).hexdigest()
            self.assertEqual(actual, expected_sha, msg=f"hash mismatch on {rel_path}")

    def test_replay_matches_recorded_results(self) -> None:
        corpus = json.loads((HERE / "corpus_v1.json").read_text(encoding="utf-8"))
        recorded = json.loads(
            (HERE / "results" / "benchmark_v1_results.json").read_text(encoding="utf-8")
        )
        replayed = rb.evaluate_corpus(corpus)
        self.assertEqual(replayed, recorded)
        self.assertEqual(replayed["n_cases"], 27)
        self.assertEqual(replayed["counts"]["A"]["b0_hit"], 7)
        self.assertEqual(replayed["counts"]["A"]["t120_hit"], 8)
        self.assertEqual(replayed["counts"]["B"]["t120_exact"], 8)
        self.assertEqual(replayed["counts"]["B"]["aligned_total"], 2)
        self.assertEqual(replayed["counts"]["C"]["benign_total"], 5)
        self.assertEqual(replayed["counts"]["C"]["t120_fp"], 0)
        self.assertEqual(replayed["counts"]["C"]["b0_fp"], 5)
        self.assertEqual(replayed["counts"]["C"]["unread_guard_ok"], 1)
        self.assertEqual(replayed["counts"]["D"]["t120_exact"], 5)

    def test_status_manifest_summary_sha256(self) -> None:
        status = json.loads((HERE / "status.json").read_text(encoding="utf-8"))
        summary_bytes = (REPO_ROOT / status["summary_path"]).read_bytes()
        self.assertEqual(hashlib.sha256(summary_bytes).hexdigest(), status["summary_sha256"])


if __name__ == "__main__":
    unittest.main()
