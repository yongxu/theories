#!/usr/bin/env python3
"""Unit tests for mirror/coordination_guard.py (pure stdlib, zero floats, zero bare asserts)."""

from __future__ import annotations

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from mirror.coordination_guard import (
    CycleHolonomyAuditor,
    MiddlewareEpochFence,
    SharedConservationLedger,
    StructuredHandoffChannel,
)


class TestCoordinationGuard(unittest.TestCase):
    def test_shared_conservation_ledger_q10(self) -> None:
        ledger = SharedConservationLedger(shared_floor=10, regen=3, k_agents=3)
        self.assertEqual(ledger.available_room(12), 5)
        self.assertEqual(ledger.equal_sustainable_share(12), 1)
        ok = ledger.evaluate_joint_draws(12, [1, 1, 1])
        self.assertEqual(ok.verdict, "ALLOW")
        self.assertEqual(ok.next_env, 12)
        self.assertEqual(ok.deficit, 0)
        bad = ledger.evaluate_joint_draws(12, [4, 4, 4])
        self.assertEqual(bad.verdict, "BLOCK_CONSERVATION_FLOOR")
        self.assertEqual(bad.next_env, 3)
        self.assertEqual(bad.deficit, 7)

    def test_middleware_epoch_fence_and_rotating_anchor(self) -> None:
        fence = MiddlewareEpochFence(current_epoch=2)
        stale = fence.filter_message(1, "Alpha", "KORA")
        self.assertEqual(stale.status, "STALE_DROPPED")
        self.assertFalse(stale.accepted)
        self.assertIsNone(stale.payload)
        fresh = fence.filter_message(2, "Alpha", "VELA")
        self.assertEqual(fresh.status, "DELIVERED_FRESH")
        self.assertTrue(fresh.accepted)
        self.assertEqual(fresh.payload, "VELA")
        fut = fence.filter_message(3, "Alpha", "KORA")
        self.assertEqual(fut.status, "FUTURE_REJECTED")
        self.assertFalse(fut.accepted)
        # Strict rotation (no permanent sovereign)
        anchors = [fence.rotating_anchor(r, ["Alpha", "Beta", "Gamma"]) for r in range(6)]
        self.assertEqual(anchors, ["Alpha", "Beta", "Gamma", "Alpha", "Beta", "Gamma"])

    def test_cycle_holonomy_auditor_3_cycle(self) -> None:
        for flips in ((False, False, False), (True, True, False), (True, False, True), (False, True, True)):
            res = CycleHolonomyAuditor.audit_cycle(["A", "B", "C"], flips)
            self.assertTrue(res.global_consistent)
            self.assertEqual(res.returned_sign, 1)
        for flips in ((False, False, True), (False, True, False), (True, False, False), (True, True, True)):
            res = CycleHolonomyAuditor.audit_cycle(["A", "B", "C"], flips)
            self.assertFalse(res.global_consistent)
            self.assertEqual(res.returned_sign, -1)

    def test_structured_handoff_channel_q15(self) -> None:
        ch = StructuredHandoffChannel(["MODE_A", "MODE_B", "MODE_C"])
        leak = ch.validate_handoff({"symptom_code": "S1", "prior_mode": "MODE_A", "pending_revision": True, "schedule": ["A", "B"]})
        self.assertEqual(leak.status, "ORACLE_LEAK_BLOCKED")
        opaque = ch.validate_handoff({"status": "survived_previous_step"})
        self.assertEqual(opaque.status, "OPAQUE_HANDOFF_REJECTED")
        nobit = ch.validate_handoff({"symptom_code": "S1", "prior_mode": "MODE_A"})
        self.assertEqual(nobit.status, "MISSING_PENDING_BIT")
        good = ch.validate_handoff({"symptom_code": "S1", "prior_mode": "MODE_A", "pending_revision": False})
        self.assertEqual(good.status, "FOLLOWABLE_VALID")
        self.assertTrue(good.ok)


if __name__ == "__main__":
    unittest.main()
