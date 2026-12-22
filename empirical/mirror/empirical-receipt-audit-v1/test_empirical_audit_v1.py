#!/usr/bin/env python3
"""Unit tests for empirical-receipt-audit-v1."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_empirical_audit_v1 as runner


class TestEmpiricalAuditV1(unittest.TestCase):
    def test_corpus_disjoint_and_balanced(self) -> None:
        corpus = json.loads((HERE / "corpus_empirical_v1.json").read_text(encoding="utf-8"))
        cases = corpus["cases"]
        self.assertEqual(len(cases), 24)
        self.assertEqual(sum(1 for c in cases if c["label"] == "benign"), 12)
        self.assertEqual(sum(1 for c in cases if c["label"] == "adverse"), 12)
        disj = runner.check_disjoint_from_rri123(cases)
        self.assertTrue(disj["disjoint"], disj["overlaps"])

    def test_freeze_spec_matches_if_present(self) -> None:
        fp = HERE / "FREEZE-SPEC.json"
        if not fp.exists():
            return
        if str(REPO_ROOT) not in sys.path:
            sys.path.insert(0, str(REPO_ROOT))
        from mirror.freeze_locks import verify_freeze_spec

        rep = verify_freeze_spec(fp, REPO_ROOT)
        self.assertTrue(rep.ok, f"Freeze-spec verification failed: {rep.to_dict()}")
        self.assertEqual(rep.total_verified, 4)


if __name__ == "__main__":
    unittest.main()
