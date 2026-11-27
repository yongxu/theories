#!/usr/bin/env python3
"""Unit tests for premise_normalizer.py and premise_standardization_plan.json.

AI-written (27 November 2026, Synergy Front, branch feat/synergy-front-20261127).
Strictly `-B -O`-safe (zero `assert` statements; uses `self.assert*`).
"""

from __future__ import annotations

import ast
import hashlib
import json
import sys
import unittest
from pathlib import Path

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import analyze_spine_and_hypotheses as analyzer  # noqa: E402
import premise_normalizer as normalizer  # noqa: E402


def _records_digest(records_dir: Path) -> str:
    h = hashlib.sha256()
    for rf in sorted(records_dir.glob("*.json")):
        h.update(rf.name.encode("utf-8"))
        h.update(b":")
        h.update(hashlib.sha256(rf.read_bytes()).digest())
        h.update(b"\n")
    return h.hexdigest()


class TestPremiseNormalizer(unittest.TestCase):
    """Verify dry-run premise standardization parity, zero mutations, determinism, and AST hygiene."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.plan_path = HERE / "premise_standardization_plan.json"
        cls.plan = json.loads(cls.plan_path.read_text(encoding="utf-8"))

    def test_cli_check_passes(self) -> None:
        rc = normalizer.main(["--check"])
        self.assertEqual(rc, 0)

    def test_exact_counts_and_parity(self) -> None:
        pv = self.plan["parity_verification"]
        self.assertTrue(pv["exact_parity_verified"])
        self.assertEqual(pv["measured_total_record_files"], 617)
        self.assertEqual(pv["measured_live_records"], 609)
        self.assertEqual(pv["measured_non_live_records"], 8)
        self.assertEqual(pv["measured_live_hypotheses"], 1439)
        self.assertEqual(pv["measured_distinct_wordings"], 1359)
        self.assertEqual(pv["measured_matched_top25"], 1338)
        self.assertEqual(pv["measured_residuals"], 101)
        self.assertEqual(pv["joins_md_live_hypotheses"], 1439)
        self.assertEqual(pv["joins_md_distinct_wordings"], 1359)

        self.assertEqual(len(self.plan["all_25_template_hit_counts"]), 25)
        self.assertEqual(len(self.plan["explicit_residuals"]), 101)
        self.assertEqual(len(self.plan["per_record_plans"]), 609)
        self.assertEqual(
            sum(r["raw_hypotheses_count"] for r in self.plan["per_record_plans"]),
            1439,
        )

        cs = self.plan["corpus_compression_summary"]
        self.assertEqual(cs["boilerplate_tag_ids"], ["T01", "T02", "T03", "T04", "T05", "T22"])
        self.assertEqual(cs["raw_clauses_total"], cs["factored_boilerplate_clauses"] + cs["retained_clauses"])
        self.assertGreater(cs["factored_boilerplate_clauses"], 0)
        self.assertGreater(cs["net_chars_saved_after_tags"], 0)
        self.assertTrue(self.plan["dry_run_only"])
        self.assertEqual(self.plan["live_records_mutated"], 0)

    def test_zero_mutations_to_live_records_and_byte_identical_recomputation(self) -> None:
        records_dir = analyzer.WORKTREE_ROOT / "theories/becoming/results/records"
        before_digest = _records_digest(records_dir)

        p1 = normalizer.build_standardization_plan(analyzer.WORKTREE_ROOT)
        p2 = normalizer.build_standardization_plan(analyzer.WORKTREE_ROOT)
        rc = normalizer.main(["--check"])

        after_digest = _records_digest(records_dir)
        self.assertEqual(rc, 0)
        self.assertEqual(before_digest, after_digest)
        self.assertEqual(analyzer._canonical_json(p1), analyzer._canonical_json(p2))
        self.assertEqual(
            analyzer._canonical_json(p1),
            self.plan_path.read_text(encoding="utf-8"),
        )

    def test_ast_hygiene_zero_asserts_and_no_forbidden_imports(self) -> None:
        for py_file in (HERE / "premise_normalizer.py", HERE / "test_premise_normalizer.py"):
            tree = ast.parse(py_file.read_text(encoding="utf-8"), filename=str(py_file))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"Found bare `assert` in {py_file}")
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        self.assertNotIn(
                            alias.name.split(".")[0],
                            {"numpy", "torch", "scipy", "requests", "urllib"},
                        )
                if isinstance(node, ast.ImportFrom) and node.module:
                    self.assertNotIn(
                        node.module.split(".")[0],
                        {"numpy", "torch", "scipy", "requests", "urllib"},
                    )


if __name__ == "__main__":
    unittest.main()
