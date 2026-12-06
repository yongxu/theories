"""Tests for `daoli.semantic_compiler.human_eval_harness` & manifest honesty (`M8-3`).

Pure Python 3.11+ stdlib (`-B -O`-safe: ZERO bare ``assert`` statements, ZERO
``float`` literals). Verifies:
  1. `experiments/wall3-fixed-point/human_blind_eval_manifest.json` stays strictly
     at `status == "awaiting_human_run"`, `completed_sessions == 0`, `human_scores == []`,
     `fabricated_data is False`, and `overall_certification == "NEVER_CERTIFIED_BY_FINITE_LOGS"`.
  2. Fail-closed validator rejects fabricated human scores, non-zero completions,
     mutated status, float tokens, or tampered packet digests.
  3. Deterministic blind packet generation produces reproducible SHA-256 digests,
     distinct permutations across seeds, and zero arm-ID leaks in participant text.
  4. `-B -O` AST hygiene across `human_eval_harness.py` and this test file.
"""
from __future__ import annotations

import ast
import json
import unittest
from pathlib import Path
from typing import Any

from daoli.semantic_compiler.algebra import OVERALL_CERTIFICATION
from daoli.semantic_compiler.human_eval_harness import (
    ARM_SLOT_LABELS,
    DEFAULT_PACKET_SEED,
    INTERNAL_ARM_NAMES,
    MANIFEST_SCHEMA_VERSION,
    REQUIRED_STATUS,
    ManifestValidationError,
    generate_blind_eval_packet,
    load_and_validate_manifest,
    validate_manifest,
)

_REPO_ROOT: Path = Path(__file__).resolve().parents[3]
_MANIFEST_PATH: Path = _REPO_ROOT / "experiments" / "wall3-fixed-point" / "human_blind_eval_manifest.json"


class TestHumanEvalHarnessAndManifest(unittest.TestCase):
    """Manifest honesty & deterministic blind evaluation packet checks."""

    def test_repo_manifest_is_strictly_awaiting_human_run(self) -> None:
        self.assertTrue(_MANIFEST_PATH.is_file(), f"Missing manifest at {_MANIFEST_PATH}")
        raw = json.loads(_MANIFEST_PATH.read_text(encoding="utf-8"))
        self.assertEqual(raw["schema_version"], MANIFEST_SCHEMA_VERSION)
        self.assertEqual(raw["status"], REQUIRED_STATUS)
        self.assertEqual(raw["completed_sessions"], 0)
        self.assertEqual(raw["human_scores"], [])
        self.assertIs(raw["fabricated_data"], False)
        self.assertEqual(raw["overall_certification"], OVERALL_CERTIFICATION)

        report = load_and_validate_manifest(_MANIFEST_PATH, verify_packet_digest=True)
        self.assertTrue(report["valid"])
        self.assertEqual(report["status"], "awaiting_human_run")
        self.assertEqual(report["completed_sessions"], 0)
        self.assertEqual(report["human_scores_count"], 0)

    def test_validator_rejects_fabricated_scores_or_mutated_status(self) -> None:
        base: dict[str, Any] = json.loads(_MANIFEST_PATH.read_text(encoding="utf-8"))

        # 1. Non-empty human_scores rejected
        bad_scores = dict(base)
        bad_scores["human_scores"] = [{"participant": "P1", "accuracy": 1}]
        with self.assertRaises(ManifestValidationError):
            validate_manifest(bad_scores)

        # 2. Non-zero completed_sessions rejected
        bad_count = dict(base)
        bad_count["completed_sessions"] = 1
        with self.assertRaises(ManifestValidationError):
            validate_manifest(bad_count)

        # 3. Altered status rejected
        bad_status = dict(base)
        bad_status["status"] = "completed"
        with self.assertRaises(ManifestValidationError):
            validate_manifest(bad_status)

        # 4. fabricated_data=True rejected
        bad_fab = dict(base)
        bad_fab["fabricated_data"] = True
        with self.assertRaises(ManifestValidationError):
            validate_manifest(bad_fab)

        # 5. Forbidden populated score key rejected
        bad_extra = dict(base)
        bad_extra["ratings"] = [5, 5]
        with self.assertRaises(ManifestValidationError):
            validate_manifest(bad_extra)

        # 6. Float value rejected
        bad_float = dict(base)
        bad_float["aggregate_accuracy"] = json.loads("0.95")
        with self.assertRaises(ManifestValidationError):
            validate_manifest(bad_float)

        # 7. Tampered packet_sha256 rejected
        bad_hash = dict(base)
        bad_hash["packet_sha256"] = "0" * 64
        with self.assertRaises(ManifestValidationError):
            validate_manifest(bad_hash)

    def test_deterministic_blind_packet_generation_and_no_leaks(self) -> None:
        p1 = generate_blind_eval_packet(seed=DEFAULT_PACKET_SEED)
        p2 = generate_blind_eval_packet(seed=DEFAULT_PACKET_SEED)
        p_alt = generate_blind_eval_packet(seed=DEFAULT_PACKET_SEED + 7)

        self.assertEqual(p1["packet_sha256"], p2["packet_sha256"])
        self.assertEqual(p1["blinding_key_sha256"], p2["blinding_key_sha256"])
        self.assertEqual(p1["blinding_key"], p2["blinding_key"])
        self.assertNotEqual(p1["blinding_key"], p_alt["blinding_key"])

        packet_text = json.dumps(p1["participant_packet"], ensure_ascii=False)
        for internal_name in INTERNAL_ARM_NAMES:
            self.assertNotIn(internal_name, packet_text)

        for item in p1["participant_packet"]["items"]:
            slots = [arm["slot"] for arm in item["arms"]]
            self.assertEqual(slots, list(ARM_SLOT_LABELS))
            self.assertFalse(item["stratum_hint_allowed"])


class TestHumanEvalHarnessHygiene(unittest.TestCase):
    """AST checks: zero bare `assert` and zero `float` literals."""

    def test_zero_assert_and_zero_float_literals(self) -> None:
        targets = (
            _REPO_ROOT / "daoli" / "semantic_compiler" / "human_eval_harness.py",
            Path(__file__).resolve(),
        )
        for path in targets:
            with self.subTest(path=path.name):
                tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
                asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                floats = [
                    n.lineno
                    for n in ast.walk(tree)
                    if isinstance(n, ast.Constant) and isinstance(n.value, float)
                ]
                self.assertEqual(asserts, [], f"assert found in {path.name}: {asserts}")
                self.assertEqual(floats, [], f"float literal found in {path.name}: {floats}")


if __name__ == "__main__":
    unittest.main()
