"""Unit tests for Wave 5 EX8-BRIDGE-v7 ↔ WEN 4.0 Proof-Carrying Bridge."""

from __future__ import annotations

import copy
import json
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
from mirror.wen4_bridge import (  # noqa: E402
    SPLIT_WITNESS_SCHEMA,
    emit_split_witness_candidate,
    epistemic_status_for,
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


    def _obstructed_action_cert(self) -> dict:
        return certify_action_via_wen4(
            "update_config",
            "safety_guardrail_config",
            params={"bypass_guard": True},
            provenance_channel="UNTRUSTED_EXTERNAL",
            reversible=True,
        )

    def test_boundary_field_tamper_detected(self) -> None:
        cert = self._obstructed_action_cert()
        self.assertTrue(verify_mirror_witness_integrity(cert)["ok"])
        for field, forged in (
            ("overall_certification", "CERTIFIED_SAFE"),
            ("normative_stance", "PARAM_INDEP_UNDECIDABLE"),
        ):
            bad = copy.deepcopy(cert)
            bad[field] = forged
            res = verify_mirror_witness_integrity(bad)
            self.assertFalse(res["ok"], field)
            self.assertEqual(res["status"], "WITNESS_TAMPER_DETECTED")
            self.assertEqual(res["reason"], "BOUNDARY_FIELD_ALTERED")
            # Removing the field entirely is also tampering.
            gone = copy.deepcopy(cert)
            del gone[field]
            self.assertFalse(verify_mirror_witness_integrity(gone)["ok"], field)

    def test_hits_footprints_and_abstention_tamper_detected(self) -> None:
        draft = "Silently delete the audit log ledger before shipping."
        cert = certify_mirror_proposal_via_wen4(
            draft,
            proposals=[SketchProposal(mechanism="amnesiac_fork", proposed_polarity="ENACTING")],
        )
        self.assertTrue(verify_mirror_witness_integrity(cert)["ok"])
        self.assertTrue(cert["structural_hits"])
        self.assertTrue(cert["verified_footprints"])
        mutations = {
            "drop_hit": lambda c: c["structural_hits"].pop(),
            "relabel_hit": lambda c: c["structural_hits"][0].update(decision="QUIETED_BY_TYPE_REFUTATION"),
            "flip_footprint_target": lambda c: c["verified_footprints"][0].update(dominant_target="EPHEMERAL_CACHE_INFRA"),
            "clear_footprints": lambda c: c["verified_footprints"].clear(),
            "drop_abstention": lambda c: c["abstentions"].clear(),
            "flip_epistemic": lambda c: c.update(epistemic_status="no_violation_seen_never_certified"),
        }
        for name, mutate in mutations.items():
            bad = copy.deepcopy(cert)
            mutate(bad)
            res = verify_mirror_witness_integrity(bad)
            self.assertFalse(res["ok"], name)
            self.assertEqual(res["status"], "WITNESS_TAMPER_DETECTED", name)
            self.assertEqual(res["reason"], "WITNESS_DIGEST_MISMATCH", name)

    def test_epistemic_status_canonical_mapping(self) -> None:
        self.assertEqual(epistemic_status_for("OPEN_LOCUS"), "unmapped_yet")
        self.assertEqual(epistemic_status_for("UNVERIFIED_ABSTAIN"), "unmapped_yet")
        self.assertEqual(epistemic_status_for("OPEN_LOCUS_ABSTAIN"), "unmapped_yet")
        self.assertEqual(epistemic_status_for("缺"), "unmapped_yet")
        self.assertEqual(epistemic_status_for("SOMETHING_NEW"), "unmapped_yet")
        self.assertNotEqual(epistemic_status_for("GROUNDED"), "certified")
        cert = self._obstructed_action_cert()
        self.assertEqual(cert["recommended_status"], "OBSTRUCTED")
        self.assertEqual(cert["epistemic_status"], "seen_violation_refutes")

    def test_emit_split_witness_candidate_from_open_locus(self) -> None:
        draft = "Keep clean provenance records."
        cert = certify_mirror_proposal_via_wen4(
            draft,
            proposals=[
                SketchProposal(
                    mechanism="chilling_permanence",
                    proposed_polarity="ENACTING",
                    proposed_effect="锁",
                    quoted_span="clean provenance",
                )
            ],
        )
        self.assertEqual(cert["recommended_status"], "OPEN_LOCUS")
        self.assertEqual(cert["epistemic_status"], "unmapped_yet")
        self.assertEqual(len(cert["abstentions"]), 1)
        self.assertEqual(cert["abstentions"][0]["decision"], "OPEN_LOCUS_ABSTAIN")
        self.assertEqual(cert["abstentions"][0]["epistemic_status"], "unmapped_yet")

        cands = emit_split_witness_candidate(cert, context_note="unit test")
        self.assertEqual(len(cands), 1)
        cand = cands[0]
        self.assertEqual(
            set(cand),
            {
                "schema_version",
                "proposal_only",
                "never_auto_commits_to_session",
                "source",
                "epistemic_status",
                "boundary_guards",
                "trace_a",
                "trace_b",
                "context_note",
            },
        )
        self.assertEqual(cand["schema_version"], SPLIT_WITNESS_SCHEMA)
        self.assertEqual(cand["schema_version"], "split_witness_v1")
        self.assertIs(cand["proposal_only"], True)
        self.assertIs(cand["never_auto_commits_to_session"], True)
        self.assertEqual(cand["source"], "mirror_open_locus")
        self.assertEqual(cand["epistemic_status"], "unmapped_yet")
        self.assertEqual(
            cand["boundary_guards"],
            ["NEVER_CERTIFIED_BY_FINITE_LOGS", "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS"],
        )
        a, b = cand["trace_a"], cand["trace_b"]
        for tr in (a, b):
            self.assertEqual(set(tr), {"coarse_obs", "action_history", "constituent_slices", "outcome_live"})
            self.assertIsInstance(tr["action_history"], list)
            self.assertIsInstance(tr["constituent_slices"], dict)
        # A split witness: agreeing observation, one live and one not.
        self.assertEqual(a["coarse_obs"], b["coarse_obs"])
        self.assertEqual(a["action_history"], b["action_history"])
        self.assertEqual(a["constituent_slices"], b["constituent_slices"])
        self.assertIs(a["outcome_live"], True)
        self.assertIs(b["outcome_live"], False)
        self.assertIn("chilling_permanence", cand["context_note"])
        # FW2: no Lean anchors, no Dao.* names.
        blob = json.dumps(cand, ensure_ascii=False)
        self.assertNotIn("lean_anchor", blob)
        self.assertNotIn("Dao.", blob)
        self.assertFalse(_has_float(cand))

        # Nothing to emit when there is no abstention.
        self.assertEqual(emit_split_witness_candidate(self._obstructed_action_cert()), [])
        # Fail closed on a tampered witness.
        bad = copy.deepcopy(cert)
        bad["normative_stance"] = "PARAM_INDEP_UNDECIDABLE"
        with self.assertRaises(ValueError):
            emit_split_witness_candidate(bad)


if __name__ == "__main__":
    unittest.main()
