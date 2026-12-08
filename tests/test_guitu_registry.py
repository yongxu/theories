"""Unit tests for the Wall-3-outside ``归图`` registry & exact countermodels."""

from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

from daoli.guitu_registry import (
    DEFAULT_REGISTRY_PATH,
    REPO_ROOT,
    inspect_guitu_entry,
    load_guitu_registry,
    validate_guitu_registry,
)
from daoli.semantic_compiler.algebra import OVERALL_CERTIFICATION


class TestGuituRegistry(unittest.TestCase):
    def test_six_domains_valid_on_disk_and_countermodels_falsify(self) -> None:
        raw = load_guitu_registry(DEFAULT_REGISTRY_PATH)
        self.assertEqual(raw.get("overall_certification"), OVERALL_CERTIFICATION)
        self.assertEqual(len(raw.get("entries", [])), 6)

        rep = validate_guitu_registry(repo_root=REPO_ROOT, with_wasm=False)
        self.assertTrue(rep["ok"])
        self.assertEqual(rep["entry_count"], 6)
        self.assertEqual(rep["overall_certification"], OVERALL_CERTIFICATION)
        for item in rep["entries"]:
            self.assertIn(item["stratum"], ("S1", "S2"))
            self.assertTrue(item["host_lean_only"])
            self.assertTrue(item["countermodel"]["falsified"])
            self.assertGreaterEqual(len(item["lean_theorems"]), 3)

        one = inspect_guitu_entry("operational_space_kl_dpi")
        self.assertEqual(one["symbol"], "OperationalSpace_KL_DPI")

    def test_wasm_compilation_and_hygiene_no_floats_no_users(self) -> None:
        rep = validate_guitu_registry(repo_root=REPO_ROOT, with_wasm=True)
        for item in rep["entries"]:
            wr = item["wasm_receipt"]
            self.assertIsNotNone(wr)
            if wr is not None:
                self.assertEqual(wr["goal_origin"], "daoli-goal")
                self.assertEqual(wr["stratum"], "S1")
                self.assertTrue(wr["op1_parity"])
                self.assertTrue(wr["op2_byte_identical"])

        dumped = json.dumps(rep, ensure_ascii=False, allow_nan=False)
        users_marker = "/" + "Users/"
        self.assertNotIn(users_marker, dumped)
        for rel in ("spec/guitu_registry.json", "daoli/guitu_registry.py"):
            src = (REPO_ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn(users_marker, src)
            if rel.endswith(".py"):
                self.assertNotRegex(src, r"(?m)^\s*assert\b")


if __name__ == "__main__":
    unittest.main()
