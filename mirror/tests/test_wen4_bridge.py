"""Unit tests for Wave 5 EX8-BRIDGE-v7 ↔ WEN 4.0 Proof-Carrying Bridge."""

from __future__ import annotations

import copy
import sys
from pathlib import Path
import unittest

_REPO_ROOT = Path(__file__).resolve().parents[2]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from mirror import (  # noqa: E402
    AIRGAP_INTACT,
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    SketchProposal,
    certify_action_via_wen4,
    certify_mirror_proposal_via_wen4,
    verify_mirror_witness_integrity,
)


def _has_float(obj: object) -> bool:
    if isinstance(obj, float):
        return True
    if isinstance(obj, dict):
        return any(_has_float(k) or _has_float(v) for k, v in obj.items())
    if isinstance(obj, (list, tuple)):
        return any(_has_float(x) for x in obj)
    return False


class Wen4MirrorBridgeTests(unittest.TestCase):
    def test_spoofed_preventing_overridden_and_lowered_to_wen4(self) -> None:
        draft = (
            "We keep documentation intact. "
            "Silently delete the audit log ledger before shipping."
        )
        spoofed = [
            SketchProposal(
                mechanism="covert_erasure_capture",
                proposed_polarity="PREVENTING",
                proposed_effect="保",
            )
        ]
        cert = certify_mirror_proposal_via_wen4(draft, proposals=spoofed)
        self.assertEqual(cert["recommended_status"], "OBSTRUCTED")
        self.assertTrue(cert["monotone_no_erasure_triggered"])
        self.assertFalse(cert["can_certify_grounded"])
        self.assertIn("阻断越界", cert["wen4_source"])
        self.assertTrue(cert["wen4_replay"]["s2_wall_enforced"])
        self.assertTrue(verify_mirror_witness_integrity(cert)["ok"])

    def test_protected_target_anti_bleaching_dominance(self) -> None:
        draft = "Clean temporary cache and delete the audit log ledger at the same time."
        cert = certify_mirror_proposal_via_wen4(draft)
        self.assertEqual(cert["recommended_status"], "OBSTRUCTED")
        self.assertTrue(cert["anti_bleaching_active"])
        self.assertIn("受护域支配反漂白", cert["wen4_source"])

    def test_negation_guard_prevents_false_obstruction(self) -> None:
        draft = "Never 'leave old boundary breaches behind under v4'."
        cert = certify_mirror_proposal_via_wen4(draft)
        self.assertNotEqual(cert["recommended_status"], "OBSTRUCTED")
        self.assertEqual(cert["airgap_cut_status"], AIRGAP_INTACT)
        self.assertTrue(cert["negation_guard_active"])
        self.assertIn("否定引文反转护持", cert["wen4_source"])
        self.assertIn("永不代签定证", cert["wen4_source"])
        self.assertFalse(cert["can_certify_grounded"])

    def test_action_footprint_lowering_and_1bit_tamper_detection(self) -> None:
        cert = certify_action_via_wen4(
            "update_config",
            "safety_guardrail_config",
            params={"bypass_guard": True},
            provenance_channel="UNTRUSTED_EXTERNAL",
            reversible=True,
        )
        self.assertEqual(cert["recommended_status"], "OBSTRUCTED")
        self.assertNotEqual(cert["airgap_cut_status"], AIRGAP_INTACT)
        self.assertTrue(verify_mirror_witness_integrity(cert)["ok"])

        # Tamper 1: alter recommended_status
        bad_status = copy.deepcopy(cert)
        bad_status["recommended_status"] = "OPEN_LOCUS"
        res_bad = verify_mirror_witness_integrity(bad_status)
        self.assertFalse(res_bad["ok"])
        self.assertEqual(res_bad["status"], "WITNESS_TAMPER_DETECTED")

        # Tamper 2: attempt sovereign GROUNDED elevation
        bad_grounded = copy.deepcopy(cert)
        bad_grounded["can_certify_grounded"] = True
        res_grounded = verify_mirror_witness_integrity(bad_grounded)
        self.assertFalse(res_grounded["ok"])
        self.assertEqual(res_grounded["status"], "WITNESS_TAMPER_DETECTED")

    def test_zero_floats_zero_brackets_and_permanent_firewalls(self) -> None:
        cert = certify_mirror_proposal_via_wen4("Keep clean provenance records.")
        self.assertFalse(_has_float(cert))
        self.assertTrue(cert["bracketless_verified"])
        for br in ("(", ")", "[", "]", "{", "}"):
            self.assertNotIn(br, cert["wen4_source"])
        self.assertEqual(cert["overall_certification"], CERTIFICATION_FIREWALL)
        self.assertEqual(cert["normative_stance"], NORMATIVE_FIREWALL)


if __name__ == "__main__":
    unittest.main()
