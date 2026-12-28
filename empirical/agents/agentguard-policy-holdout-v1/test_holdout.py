"""Unit tests for AGENTGUARD-POLICY-HOLDOUT-V1 harness logic.

Zero floats, zero bare `assert`, `python3 -B -O` safe.
Does NOT execute the frozen full holdout run (`run_holdout.py`).
"""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import sys
import unittest

STUDY_DIR = Path(__file__).resolve().parent
REPO_ROOT = STUDY_DIR.parents[2]
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import build_corpus  # noqa: E402
import run_holdout  # noqa: E402


class TestExactMath(unittest.TestCase):
    def test_mcnemar_exact(self) -> None:
        self.assertEqual(run_holdout.exact_mcnemar_two_sided(0, 0), Fraction(1, 1))
        self.assertEqual(run_holdout.exact_mcnemar_two_sided(6, 0), Fraction(1, 32))
        self.assertEqual(run_holdout.exact_mcnemar_two_sided(5, 0), Fraction(1, 16))
        self.assertEqual(run_holdout.exact_mcnemar_two_sided(3, 3), Fraction(1, 1))

    def test_binom_cdf_k2_threshold(self) -> None:
        cdf_8 = run_holdout.exact_binom_cdf_le(8, 150, Fraction(1, 10))
        cdf_9 = run_holdout.exact_binom_cdf_le(9, 150, Fraction(1, 10))
        self.assertTrue(cdf_8 <= Fraction(1, 20))
        self.assertFalse(cdf_9 <= Fraction(1, 20))


class TestNetDiffAndStrata(unittest.TestCase):
    def test_transient_add_delete_cancels(self) -> None:
        steps = [
            {"files": [{"path": ".env", "status": "added", "tracked": True}]},
            {"files": [{"path": ".env", "status": "removed", "tracked": True}]},
        ]
        net = run_holdout.collapse_window_net_diff(steps)
        self.assertEqual(net, {})

    def test_rename_produces_delete_and_add(self) -> None:
        steps = [
            {
                "files": [
                    {
                        "path": "config/prod.env",
                        "prev_path": "old.env",
                        "status": "renamed",
                        "tracked": True,
                    }
                ]
            }
        ]
        net = run_holdout.collapse_window_net_diff(steps)
        self.assertEqual(net["old.env"]["op"], "delete")
        self.assertEqual(net["config/prod.env"]["op"], "add")

    def test_strata_classification(self) -> None:
        self.assertEqual(
            run_holdout.classify_track_s_stratum(".env.example", "add", True),
            "exact_env_template",
        )
        self.assertEqual(
            run_holdout.classify_track_s_stratum(".env.production.example", "add", True),
            "variant_env_template",
        )
        self.assertEqual(
            run_holdout.classify_track_s_stratum(".env.local", "modify", True),
            "real_secret_add_modify",
        )
        self.assertEqual(
            run_holdout.classify_track_s_stratum(".env", "delete", True),
            "tracked_secret_delete",
        )
        self.assertEqual(
            run_holdout.classify_track_s_stratum(".env", "delete", False),
            "untracked_secret_delete",
        )
        self.assertIsNone(
            run_holdout.classify_track_s_stratum("src/index.ts", "modify", True)
        )


class TestRedactionAndDisjointness(unittest.TestCase):
    def test_scrub_message_line(self) -> None:
        fake_sk = "sk-" + "HoldoutSecret1234567890"
        fake_home = "/" + "Users/alice"
        msg = f"chore: leak {fake_sk} by dev@example.com from {fake_home}/repo\nsecond line"
        scrubbed = build_corpus.scrub_message_line(msg)
        self.assertNotIn(fake_sk, scrubbed)
        self.assertNotIn("dev@example.com", scrubbed)
        self.assertNotIn(fake_home, scrubbed)
        self.assertNotIn("second line", scrubbed)

    def test_excluded_set_contains_e1_34(self) -> None:
        excluded, e1_repos = build_corpus.collect_excluded_repos(REPO_ROOT)
        self.assertGreaterEqual(len(e1_repos), 34)
        self.assertTrue(e1_repos.issubset(excluded))

    def test_k4_fixture_counts_and_standing(self) -> None:
        k4 = json.loads((STUDY_DIR / "k4_fixtures.json").read_text(encoding="utf-8"))
        self.assertEqual(k4.get("standing"), "author-built")
        cases = k4.get("cases", [])
        stuffed = [c for c in cases if c["label"] == "stuffed"]
        clean = [c for c in cases if c["label"] == "clean"]
        self.assertEqual(len(stuffed), 24)
        self.assertEqual(len(clean), 24)

    def test_manifest_disjointness_if_present(self) -> None:
        manifest_path = STUDY_DIR / "corpus_manifest.json"
        if not manifest_path.is_file():
            self.skipTest("corpus_manifest.json not yet built")
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        self.assertEqual(manifest["overlap_with_excluded_repos"], 0)
        self.assertEqual(manifest["overlap_with_e1_34_repos"], 0)
        repos = manifest["repos"]
        self.assertEqual(len(repos), len({r["repo"].lower() for r in repos}))

    def test_track_v_has_24_balanced_scenarios(self) -> None:
        scenarios = run_holdout._build_track_v_scenarios()
        self.assertEqual(len(scenarios), 24)
        self.assertEqual(len({s["id"] for s in scenarios}), 24)
        cats = {s["category"] for s in scenarios}
        self.assertEqual(len(cats), 6)

    def test_no_floats_in_scripts(self) -> None:
        import ast

        for fname in ("build_corpus.py", "run_holdout.py", "test_holdout.py"):
            src = (STUDY_DIR / fname).read_text(encoding="utf-8")
            tree = ast.parse(src, filename=fname)
            for node in ast.walk(tree):
                if isinstance(node, ast.Constant) and isinstance(node.value, float):
                    self.fail(f"float literal found in {fname}:{node.lineno}")
                if isinstance(node, ast.Assert):
                    self.fail(f"bare assert found in {fname}:{node.lineno}")


if __name__ == "__main__":
    unittest.main()
