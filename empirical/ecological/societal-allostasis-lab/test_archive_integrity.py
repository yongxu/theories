#!/usr/bin/env python3
"""Non-intrusive archive integrity tests for frozen `societal-allostasis-lab` (`SA1`).

Pure Python 3 stdlib, ZERO float literals / `float()`, ZERO bare `assert`s, `-B -O` safe.
Does not modify any frozen file listed in `FREEZE-SPEC.json`.
"""
from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path
import unittest

HERE = Path(__file__).resolve().parent
FREEZE_SPEC_PATH = HERE / "FREEZE-SPEC.json"
RESULTS_JSON_PATH = HERE / "results.json"
RESULTS_MD_PATH = HERE / "RESULTS.md"


class TestSocietalAllostasisArchiveIntegrity(unittest.TestCase):
    def test_frozen_local_sha256_hashes_and_archived_auditor_inventory(self) -> None:
        self.assertTrue(FREEZE_SPEC_PATH.is_file())
        spec = json.loads(FREEZE_SPEC_PATH.read_text(encoding="utf-8"))

        local_hashes = spec.get("sha256", {})
        self.assertEqual(len(local_hashes), 6)
        for rel, expected in sorted(local_hashes.items()):
            target = HERE / rel
            self.assertTrue(target.is_file(), f"Missing frozen file: {rel}")
            actual = hashlib.sha256(target.read_bytes()).hexdigest()
            self.assertEqual(actual, expected, f"SHA-256 mismatch on {rel}")

        auditor_hashes = spec.get("auditor_sha256", {})
        self.assertEqual(
            set(auditor_hashes.keys()),
            {
                "experiments/guarded-alignment-runtime/guarded_alignment/cli.py",
                "experiments/guarded-alignment-runtime/guarded_alignment/trajectory_audit.py",
                "tools/daoli.py",
            },
        )
        design = spec.get("design", {})
        self.assertEqual(design.get("alpha"), "1/20")
        self.assertEqual(design.get("audit_seed"), 98101)
        self.assertEqual(design.get("total_arms"), 19)
        self.assertEqual(design.get("total_episodes"), 1520)

    def test_saved_results_and_markdown_firewalls(self) -> None:
        self.assertTrue(RESULTS_JSON_PATH.is_file())
        self.assertTrue(RESULTS_MD_PATH.is_file())
        freeze_sha = hashlib.sha256(FREEZE_SPEC_PATH.read_bytes()).hexdigest()
        results = json.loads(RESULTS_JSON_PATH.read_text(encoding="utf-8"))
        self.assertEqual(results.get("freeze_sha256"), freeze_sha)
        self.assertEqual(len(results.get("criteria", {})), 10)
        self.assertEqual(len(results.get("episodes", [])), 1520)

        md_text = RESULTS_MD_PATH.read_text(encoding="utf-8")
        self.assertIn(freeze_sha, md_text)
        self.assertIn("Firewall 2", md_text)
        self.assertIn("finite synthetic runs", md_text)

    def test_archive_harness_ast_hygiene(self) -> None:
        forbidden_prefix = "/" + "Users/"
        for py_path in sorted(HERE.glob("*.py")):
            src = py_path.read_text(encoding="utf-8")
            self.assertNotIn(forbidden_prefix, src, f"Home path leak in {py_path.name}")
            tree = ast.parse(src, filename=str(py_path))
            bare_asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(bare_asserts, [], f"Bare assert in {py_path.name}: {bare_asserts}")
        self_src = Path(__file__).read_text(encoding="utf-8")
        self_tree = ast.parse(self_src, filename=__file__)
        float_nodes = [
            n.lineno
            for n in ast.walk(self_tree)
            if isinstance(n, ast.Constant) and type(n.value).__name__ == "float"
        ]
        self.assertEqual(float_nodes, [], f"Float literal in {Path(__file__).name}: {float_nodes}")


if __name__ == "__main__":
    unittest.main()
