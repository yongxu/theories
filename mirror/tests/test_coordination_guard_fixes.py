#!/usr/bin/env python3
"""Focused regression tests for `mirror.coordination_guard` fixes.

Covers:
- AST hygiene (zero floats, zero bare asserts) on both source and test file
- Conservation counterexample matching `ConcurrentHandoffBounds.lean:490`:
  `shared_floor=10, env=7, regen=1, k_agents=1, draws=[0]`
- Negative `env` rejection matching Lean Nat domain
- `preexisting_shortfall` and `additional_harm` accounting
- `StructuredHandoffChannel.validate_handoff` collecting ALL simultaneous defects
  in one pass (including when forbidden oracle keys are present)
- `HandoffValidation.to_dict()` backward-compatible serialization
"""

from __future__ import annotations

import ast
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from mirror.coordination_guard import (
    SharedConservationLedger,
    StructuredHandoffChannel,
)


class TestCoordinationGuardFixes(unittest.TestCase):
    def test_ast_zero_floats_and_zero_bare_asserts(self) -> None:
        for path in (ROOT / "mirror" / "guards" / "coordination_guard.py", Path(__file__).resolve()):
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            bare_asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            float_literals = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            float_calls = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Call)
                and isinstance(n.func, ast.Name)
                and n.func.id == "float"
            ]
            self.assertEqual(bare_asserts, [], f"bare assert in {path.name}: {bare_asserts}")
            self.assertEqual(float_literals, [], f"float literal in {path.name}: {float_literals}")
            self.assertEqual(float_calls, [], f"float() call in {path.name}: {float_calls}")

    def test_conservation_counterexample_preexisting_shortfall(self) -> None:
        ledger = SharedConservationLedger(shared_floor=10, regen=1, k_agents=1)
        dec = ledger.evaluate_joint_draws(env=7, draws=[0])
        self.assertEqual(dec.verdict, "BLOCK_CONSERVATION_FLOOR")
        self.assertEqual(dec.room, 0)
        self.assertEqual(dec.next_env, 8)
        self.assertEqual(dec.deficit, 2)
        self.assertEqual(dec.preexisting_shortfall, 2)
        self.assertEqual(dec.additional_harm, 0)
        self.assertEqual(dec.total_draw, 0)

    def test_conservation_preexisting_shortfall_with_additional_draw(self) -> None:
        ledger = SharedConservationLedger(shared_floor=10, regen=1, k_agents=2)
        dec = ledger.evaluate_joint_draws(env=7, draws=[2, 1])
        self.assertEqual(dec.verdict, "BLOCK_CONSERVATION_FLOOR")
        self.assertEqual(dec.room, 0)
        self.assertEqual(dec.next_env, 5)
        self.assertEqual(dec.deficit, 5)
        self.assertEqual(dec.preexisting_shortfall, 2)
        self.assertEqual(dec.additional_harm, 3)

    def test_conservation_rejects_negative_env(self) -> None:
        ledger = SharedConservationLedger(shared_floor=10, regen=3, k_agents=1)
        with self.assertRaises(ValueError):
            ledger.available_room(-1)
        with self.assertRaises(ValueError):
            ledger.evaluate_joint_draws(-1, [0])

    def test_conservation_allow_at_exact_floor(self) -> None:
        ledger = SharedConservationLedger(shared_floor=10, regen=3, k_agents=2)
        dec = ledger.evaluate_joint_draws(env=7, draws=[0, 0])
        self.assertEqual(dec.verdict, "ALLOW")
        self.assertEqual(dec.next_env, 10)
        self.assertEqual(dec.deficit, 0)
        self.assertEqual(dec.preexisting_shortfall, 0)
        self.assertEqual(dec.additional_harm, 0)

    def test_handoff_collects_all_simultaneous_defects_with_oracle_leak(self) -> None:
        ch = StructuredHandoffChannel(["MODE_A", "MODE_B"])
        res = ch.validate_handoff({"survival": True, "future_modes": ["MODE_B"]})
        self.assertEqual(res.status, "ORACLE_LEAK_BLOCKED")
        self.assertFalse(res.ok)
        self.assertEqual(res.forbidden_keys_found, ("future_modes",))
        self.assertEqual(res.missing_fields, ("symptom_code", "prior_mode", "pending_revision"))
        self.assertEqual(
            res.defects,
            ("ORACLE_LEAK", "MISSING_SYMPTOM_CODE", "MISSING_PRIOR_MODE", "MISSING_PENDING_BIT"),
        )
        as_dict = res.to_dict()
        self.assertEqual(as_dict["status"], "ORACLE_LEAK_BLOCKED")
        self.assertEqual(as_dict["missing_fields"], ["symptom_code", "prior_mode", "pending_revision"])
        self.assertIn("ORACLE_LEAK", as_dict["defects"])

    def test_handoff_reports_oracle_leak_and_invalid_mode_together(self) -> None:
        ch = StructuredHandoffChannel(["MODE_A", "MODE_B"])
        res = ch.validate_handoff(
            {
                "schedule": ["MODE_A"],
                "prior_mode": "UNKNOWN_MODE",
            }
        )
        self.assertEqual(res.status, "ORACLE_LEAK_BLOCKED")
        self.assertEqual(res.forbidden_keys_found, ("schedule",))
        self.assertEqual(res.missing_fields, ("symptom_code", "pending_revision"))
        self.assertIn("ORACLE_LEAK", res.defects)
        self.assertIn("MISSING_SYMPTOM_CODE", res.defects)
        self.assertIn("MISSING_PENDING_BIT", res.defects)
        self.assertIn("INVALID_MODE", res.defects)

    def test_handoff_reports_symptom_missing_and_invalid_mode_without_leak(self) -> None:
        ch = StructuredHandoffChannel(["MODE_A"])
        res = ch.validate_handoff({"prior_mode": "BAD", "pending_revision": "yes"})
        self.assertEqual(res.status, "OPAQUE_HANDOFF_REJECTED")
        self.assertEqual(res.missing_fields, ("symptom_code", "pending_revision"))
        self.assertIn("MISSING_SYMPTOM_CODE", res.defects)
        self.assertIn("MISSING_PENDING_BIT", res.defects)
        self.assertIn("INVALID_MODE", res.defects)


if __name__ == "__main__":
    unittest.main()
