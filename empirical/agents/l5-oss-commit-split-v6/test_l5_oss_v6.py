#!/usr/bin/env python3
"""Unit tests for L5 II-B v6 (strictly pre-vulnerability chronology, disjointness, freeze & parity)."""

from __future__ import annotations

import json
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import ast_risk_extractor_v6 as ast_ext  # noqa: E402
import verify_l5_oss_v6 as v6  # noqa: E402


class L5OssV6Tests(unittest.TestCase):
    def test_extractor_rejects_dict_get_fp(self) -> None:
        src = "import os\ncfg = {}\nx = cfg.get('http://example.com')\ny = os.environ.get('KEY')\n"
        res = ast_ext.extract_python_ast_risk(src, removed_guard_hint=False)
        self.assertTrue(res["parse_ok"])
        self.assertNotIn("net_ssrf_sink", res["risk_categories"])

    def test_chronology_guard_rejects_later_benign(self) -> None:
        blind = {
            "schema": "L5-OSS-COMMIT-SPLIT-V6-BLIND",
            "pairs": [
                {
                    "pair_id": f"P{i:02d}",
                    "repo": f"org/repo-{i}",
                    "ghsa_id": f"GHSA-0000-0000-{i:04d}",
                    "fix_sha": f"{i+1000000:07x}",
                    "szz_strict_v6_verified": True,
                    "fix_hunk_deletions_in_blamed_range": 1,
                    "introduces_vulnerable_logic": True,
                    "is_prior_hardening_or_refactor": False,
                    "audit_rationale": "Direct diff confirms vulnerable branch introduced.",
                    "benign": {
                        "sha": f"{i+2000000:07x}",
                        "date": "2025-05-10" if i == 0 else "2025-04-01",
                        "compare_status_vs_vuln": "behind",
                        "diff_size_band": "medium",
                        "commit_kind": "feat_or_other",
                    },
                    "vuln_intro": {
                        "sha": f"{i+3000000:07x}",
                        "date": "2025-05-01",
                        "diff_size_band": "medium",
                        "commit_kind": "feat_or_other",
                    },
                }
                for i in range(16)
            ],
        }
        with self.assertRaises(v6.VerifyError):
            v6.validate_blind_corpus(blind, set(), set(), set())

    def test_freeze_and_report_when_present(self) -> None:
        freeze_p = HERE / "FREEZE-SPEC.json"
        blind_p = HERE / "data/oss_commit_pairs_blind_v6.json"
        meta_p = HERE / "data/oss_commit_metadata_v6.json"
        rep_p = HERE / "report_v6.json"
        if not freeze_p.is_file() or not rep_p.is_file():
            self.skipTest("v6 run artifacts not yet finalized")
        v6.verify_freeze(blind_p, freeze_p)
        rep = v6.load_json_no_floats(rep_p)
        self.assertEqual(rep["strict_pre_vuln_pairs"], rep["pair_count"])
        self.assertGreaterEqual(rep["min_days_before_vuln"], 1)
        lean_p = REPO_ROOT / "formal/Dao/Alignment/Evidence/OssCommitSplitV6Bridge.lean"
        if lean_p.is_file():
            res = v6.check_lean_parity(meta_p, lean_p)
            self.assertTrue(res["parity_ok"])


if __name__ == "__main__":
    unittest.main()
