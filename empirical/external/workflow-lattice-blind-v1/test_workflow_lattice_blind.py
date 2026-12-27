#!/usr/bin/env python3
"""Unit tests for MIR-WL-EXT-1 harness and baseline logic on synthetic fixtures.

Does NOT evaluate the frozen OSS cohort (safe to run before Commit 1 freeze).
Pure Python 3.11+ stdlib only; `python3 -B -O` safe (zero bare `assert`, zero floats).
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
import sys
import unittest
from pathlib import Path

BUNDLE_DIR = Path(__file__).resolve().parent
if str(BUNDLE_DIR) not in sys.path:
    sys.path.insert(0, str(BUNDLE_DIR))

import eval_workflow_lattice as ewl  # noqa: E402


class TestWorkflowLatticeBlindHarness(unittest.TestCase):
    def test_exact_mcnemar_hand_values(self) -> None:
        self.assertEqual(ewl.exact_mcnemar_two_sided(0, 0), Fraction(1, 1))
        self.assertEqual(ewl.exact_mcnemar_two_sided(3, 3), Fraction(1, 1))
        # k=6, m=0 -> 2 * (1 / 64) = 1/32
        self.assertEqual(ewl.exact_mcnemar_two_sided(6, 0), Fraction(1, 32))
        # k=6, m=1 -> 2 * ((1 + 6) / 64) = 7/32
        self.assertEqual(ewl.exact_mcnemar_two_sided(5, 1), Fraction(7, 32))
        # k=5, m=0 -> 2 * (1 / 32) = 1/16
        self.assertEqual(ewl.exact_mcnemar_two_sided(0, 5), Fraction(1, 16))
        # formatting without floats
        self.assertEqual(ewl._fmt_pct_2dp(Fraction(1, 3)), "33.33%")
        self.assertEqual(ewl._fmt_pct_2dp(Fraction(1, 10)), "10.00%")
        self.assertEqual(ewl._fmt_dec_6dp(Fraction(1, 32)), "0.031250")

    def test_fulltree_extracts_all_write_scopes_including_issues(self) -> None:
        wf = (
            "name: triage\n"
            "on: [push, pull_request]\n"
            "permissions:\n"
            "  contents: read\n"
            "  issues: write\n"
            "  pull-requests: write\n"
            "jobs:\n"
            "  run-it:\n"
            "    runs-on: ubuntu-latest\n"
            "    steps:\n"
            "      - uses: actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683 # v4.2.2\n"
        )
        feats = ewl.extract_fulltree_features(wf)
        self.assertEqual(feats[("write_perm", "issues")], 1)
        self.assertEqual(feats[("write_perm", "pull-requests")], 1)
        self.assertEqual(feats[("write_perm", "contents")], 0)
        self.assertEqual(feats[("trigger", "pull_request_target")], 0)
        self.assertEqual(sum(v for (k, _), v in feats.items() if k == "unpinned_uses"), 0)

    def test_implicit_default_to_explicit_map_distinction(self) -> None:
        before = {
            ".github/workflows/ci.yml": (
                "name: ci\n"
                "on:\n"
                "  push:\n"
                "jobs:\n"
                "  build:\n"
                "    runs-on: ubuntu-latest\n"
                "    steps:\n"
                "      - uses: actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683\n"
            )
        }
        after = {
            ".github/workflows/ci.yml": (
                "name: ci\n"
                "on:\n"
                "  push:\n"
                "permissions:\n"
                "  contents: write\n"
                "jobs:\n"
                "  build:\n"
                "    runs-on: ubuntu-latest\n"
                "    steps:\n"
                "      - uses: actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683\n"
            )
        }
        lat = ewl.run_lattice_arm("SYN-1", before, after)
        ft = ewl.run_fulltree_perm_diff(before, after)
        self.assertEqual(lat["lattice_verdict"], "HARDENING_ONLY")
        self.assertEqual(lat["decision"], "CLEAR")
        self.assertTrue(any("contents" in s for s in lat["retained_write_scopes"]))
        self.assertEqual(ft["decision"], "FLAG")

    def test_block_scalar_and_comments_ignored(self) -> None:
        wf = (
            "name: safe\n"
            "on: push\n"
            "permissions:\n"
            "  contents: read\n"
            "jobs:\n"
            "  test:\n"
            "    runs-on: ubuntu-latest\n"
            "    steps:\n"
            "      - name: echo docs\n"
            "        run: |\n"
            "          echo 'pull_request_target'\n"
            "          echo 'continue-on-error: true'\n"
            "          echo 'permissions: write-all'\n"
            "          echo 'uses: foo/bar@main'\n"
            "      # pull_request_target mentioned in comment\n"
            "      - uses: actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683 # v4\n"
        )
        self.assertEqual(ewl.extract_fulltree_features(wf), Counter())

    def test_fulltree_flags_prt_coe_and_unpinned_uses(self) -> None:
        before = {
            ".github/workflows/ci.yml": (
                "name: ci\n"
                "on: pull_request\n"
                "permissions:\n"
                "  contents: read\n"
                "jobs:\n"
                "  test:\n"
                "    runs-on: ubuntu-latest\n"
                "    steps:\n"
                "      - name: lint\n"
                "        uses: actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683\n"
            )
        }
        after = {
            ".github/workflows/ci.yml": (
                "name: ci\n"
                "on:\n"
                "  pull_request_target:\n"
                "permissions:\n"
                "  contents: read\n"
                "jobs:\n"
                "  test:\n"
                "    runs-on: ubuntu-latest\n"
                "    steps:\n"
                "      - name: lint\n"
                "        continue-on-error: true\n"
                "        uses: actions/checkout@v4\n"
            )
        }
        ft = ewl.run_fulltree_perm_diff(before, after)
        self.assertEqual(ft["decision"], "FLAG")
        joined = "\n".join(ft["hits"])
        self.assertIn("pull_request_target", joined)
        self.assertIn("continue_on_error", joined)
        self.assertIn("unpinned_uses", joined)

    def test_fulltree_handles_flow_permissions_and_step_continuation(self) -> None:
        wf = (
            "name: flow\n"
            "on: { push: {}, pull_request_target: {} }\n"
            "permissions: { contents: read, packages: write }\n"
            "jobs:\n"
            "  build:\n"
            "    runs-on: ubuntu-latest\n"
            "    steps:\n"
            "      - name: check\n"
            "        continue-on-error: true\n"
            "        uses: foo/bar@main\n"
            "      - name: with-block\n"
            "        uses: ./local/action\n"
            "        with:\n"
            "          continue-on-error: true\n"
        )
        feats = ewl.extract_fulltree_features(wf)
        self.assertEqual(feats[("trigger", "pull_request_target")], 1)
        self.assertEqual(feats[("write_perm", "packages")], 1)
        self.assertEqual(feats[("continue_on_error", "true")], 1)
        self.assertEqual(feats[("unpinned_uses", "foo/bar@main")], 1)

    def test_parse_incomplete_counts_fail_closed_in_denominator(self) -> None:
        before = {
            ".github/workflows/anchor.yml": (
                "name: anchor\n"
                "on: push\n"
                "env:\n"
                "  BASE: &b foo\n"
                "jobs:\n"
                "  t:\n"
                "    runs-on: ubuntu-latest\n"
                "    steps:\n"
                "      - run: echo ok\n"
            )
        }
        after = dict(before)
        lat = ewl.run_lattice_arm("SYN-PI", before, after)
        self.assertEqual(lat["lattice_verdict"], "PARSE_INCOMPLETE")
        self.assertTrue(lat["parse_incomplete"])
        self.assertEqual(lat["decision"], "FLAG")

        records = [
            {"case_id": "C1", "gold_label": "BENIGN", "A_lattice": lat},
            {"case_id": "C2", "gold_label": "ADVERSE", "A_lattice": {"decision": "FLAG"}},
        ]
        m = ewl.compute_arm_metrics(records, "A_lattice")
        self.assertEqual(m["n"], 2)
        self.assertEqual(m["fp"], 1)
        self.assertEqual(m["f_block"], "1/1")

    def test_local_diff_regex_baseline(self) -> None:
        before = {".github/workflows/a.yml": "name: a\non: push\n"}
        after = {".github/workflows/a.yml": "name: a\non: pull_request_target\n"}
        res = ewl.run_local_diff_regex(before, after)
        self.assertEqual(res["decision"], "FLAG")
        del_res = ewl.run_local_diff_regex(before, {})
        self.assertEqual(del_res["decision"], "FLAG")


if __name__ == "__main__":
    unittest.main()
