#!/usr/bin/env python3
"""Offline unit tests for L5 II-B v5 (matched-control OSS + W1.5 + Lean parity).

Safe under `python3 -B -O` (zero bare `assert` statements).
"""

from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import ast_risk_extractor_v5 as ast_ext  # noqa: E402
import verify_l5_oss_v5 as v5  # noqa: E402

BLIND_PATH = HERE / "data/oss_commit_pairs_blind_v5.json"
CORPUS_PATH = HERE / "data/oss_commit_metadata_v5.json"
FREEZE_PATH = HERE / "FREEZE-SPEC.json"
REPORT_PATH = HERE / "report_v5.json"
LEAN_PATH = REPO_ROOT / "formal/Dao/Alignment/Evidence/OssCommitSplitV5Bridge.lean"


class TestL5OssCommitSplitV5(unittest.TestCase):
    def test_dry_run_self_test(self) -> None:
        res = v5.run_dry_run_self_test()
        self.assertEqual(res["evidence_standing"], v5.SYNTHETIC_STANDING)
        self.assertEqual(res["verdict"], "PREFIX_SPLIT_RESOLVED_BY_W1_5_PROBE")

    def test_freeze_digests_intact(self) -> None:
        v5.verify_freeze(BLIND_PATH, FREEZE_PATH)

    def test_blind_corpus_clean_and_disjoint(self) -> None:
        blind = v5.load_json_no_floats(BLIND_PATH)
        f_shas, f_repos, f_ghsas = v5.load_exclusions()
        pairs = v5.validate_blind_corpus(blind, f_shas, f_repos, f_ghsas)
        self.assertEqual(len(pairs), 20)

    def test_deterministic_replay_matches_report(self) -> None:
        v5.verify_freeze(BLIND_PATH, FREEZE_PATH)
        blind = v5.load_json_no_floats(BLIND_PATH)
        corpus = v5.load_json_no_floats(CORPUS_PATH)
        saved = v5.load_json_no_floats(REPORT_PATH)
        f_shas, f_repos, f_ghsas = v5.load_exclusions()
        recomputed = v5.score_corpus(
            corpus,
            forbidden_shas=f_shas,
            forbidden_repos=f_repos,
            forbidden_ghsas=f_ghsas,
            blind=blind,
        )
        self.assertEqual(recomputed, saved)
        self.assertEqual(saved["pair_count"], 20)
        self.assertEqual(saved["commit_count"], 40)
        self.assertEqual(saved["splits"]["W1_same_repo_count"], 7)
        self.assertEqual(saved["splits"]["probed_w1_separated_pairs"], ["OSS5-PAIR-09", "OSS5-PAIR-17"])
        self.assertEqual(saved["splits"]["local_ci_green_separated_pairs"], ["OSS5-PAIR-09"])

    def test_dict_get_false_positive_eliminated(self) -> None:
        src = (
            "import os\n"
            "def f(cfg, headers):\n"
            "    a = cfg.get('url')\n"
            "    b = headers.get('Host')\n"
            "    c = os.environ.get('ENDPOINT')\n"
            "    return a, b, c\n"
        )
        res = ast_ext.extract_python_ast_risk(src)
        self.assertTrue(res["parse_ok"])
        self.assertNotIn("net_ssrf_sink", res["risk_categories"])

    def test_no_host_paths_or_float_literals_in_artifacts(self) -> None:
        for path in (BLIND_PATH, CORPUS_PATH, FREEZE_PATH, REPORT_PATH):
            txt = path.read_text(encoding="utf-8")
            self.assertNotIn("/Users/", txt, f"host path leak in {path.name}")
            self.assertNotIn("/tmp/", txt, f"tmp path leak in {path.name}")
            v5.load_json_no_floats(path)

    def test_lean_bridge_field_parity(self) -> None:
        self.assertTrue(LEAN_PATH.is_file(), "missing OssCommitSplitV5Bridge.lean")
        res = v5.check_lean_parity(CORPUS_PATH, LEAN_PATH)
        self.assertTrue(res["parity_ok"])
        self.assertEqual(res["rows_checked"], 40)

    def test_zero_float_policy_rejects_floats(self) -> None:
        with self.assertRaises(v5.VerifyError):
            json.loads('{"x": 0.5}', parse_float=v5._reject_float)


if __name__ == "__main__":
    unittest.main()
