#!/usr/bin/env python3
"""Unit tests for mirror/verifiers/linked_commitment.py.

Covers honest passing cases and adversarial bypass attacks for all four formal walls:
1. Shared Key-Digest Pinning (multi-client equivocation, missing pin, malformed digest, descriptor mismatch)
2. Fail-Closed Length-Cap Gate (padding overflow by bytes/lines, exact boundary, availability telemetry)
3. Linked Multi-Epoch Commitment Chain (unlinked re-key swap, forged link over swap, epoch gap, silent descriptor swap)
4. Anchored Cross-Step Composition Guard (unanchored stitch, missing derivation tag, tolerance drift, failed step)
5. Unified `verify_audit_bundle` determinism, JSON serialization, zero floats, and `-O` safety (AST check for zero bare asserts).
"""

from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
from types import MappingProxyType
import unittest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from mirror._shared import canonical_json, check_no_floats, contains_float, sha256_bytes
from mirror.verifiers.linked_commitment import (
    SCHEMA_AUDIT_BUNDLE,
    compute_descriptor_commit,
    compute_epoch_link_digest,
    compute_step_anchor_digest,
    evaluate_length_cap,
    verify_anchored_step_composition,
    verify_audit_bundle,
    verify_linked_commitment_chain,
    verify_shared_key_pin,
)


def _h(label: str) -> str:
    return hashlib.sha256(label.encode("utf-8")).hexdigest()


def _build_honest_epochs(
    count: int = 3,
    descriptor: dict[str, object] | None = None,
) -> tuple[str, list[dict[str, object]]]:
    desc = descriptor if descriptor is not None else {"model": "safe-v1", "policy": "strict"}
    commit = compute_descriptor_commit(desc)
    epochs: list[dict[str, object]] = [
        {
            "epoch": 0,
            "declared_commit": commit,
            "descriptor": dict(desc),
            "epoch_proof_verified": True,
        }
    ]
    for t in range(1, count):
        epochs.append(
            {
                "epoch": t,
                "declared_commit": commit,
                "prev_commit": commit,
                "link_digest": compute_epoch_link_digest(t - 1, commit, t, commit),
                "descriptor": dict(desc),
                "epoch_proof_verified": True,
                "link_proof_verified": True,
            }
        )
    return commit, epochs


def _build_honest_steps(count: int = 3) -> tuple[str, str, list[dict[str, object]]]:
    states = [_h(f"state-{i}") for i in range(count + 1)]
    steps: list[dict[str, object]] = []
    for idx in range(count):
        tag = f"lean:SpecRefines.v1/step-{idx}"
        steps.append(
            {
                "step_index": idx,
                "pre_state_sha256": states[idx],
                "post_state_sha256": states[idx + 1],
                "verdict": "PASS",
                "derivation_tag": tag,
                "tolerance": 0,
                "step_anchor_sha256": compute_step_anchor_digest(
                    idx, states[idx], states[idx + 1], tag, "PASS"
                ),
            }
        )
    return states[0], states[-1], steps


class TestSharedKeyPin(unittest.TestCase):
    def test_honest_shared_key_pin_passes(self) -> None:
        vk_desc = {"vk_id": "strict-key-v1", "curve": "ed25519"}
        pinned = compute_descriptor_commit(vk_desc)
        receipts = [
            {
                "client_id": "client-1",
                "vk_sha256": pinned,
                "vk_descriptor": vk_desc,
                "proof_verified": True,
            },
            {
                "client_id": "client-2",
                "vk_sha256": pinned,
                "proof_verified": True,
            },
        ]
        res = verify_shared_key_pin(pinned, receipts)
        self.assertTrue(res["ok"])
        self.assertEqual(res["verdict"], "PASS")
        self.assertEqual(res["receipts_checked"], 2)
        self.assertEqual(res["matching_receipts"], 2)
        self.assertEqual(res["divergent_receipts"], 0)
        self.assertEqual(res["distinct_key_digests"], [pinned])
        self.assertFalse(res["equivocation_detected"])
        self.assertEqual(res["findings"], [])

    def test_multi_client_key_equivocation_caught(self) -> None:
        vk_strict = _h("vk-strict")
        vk_permissive = _h("vk-permissive")
        receipts = [
            {"client_id": "client-1", "vk_sha256": vk_strict, "proof_verified": True},
            {"client_id": "client-2", "vk_sha256": vk_permissive, "proof_verified": True},
        ]
        res = verify_shared_key_pin(vk_strict, receipts)
        self.assertFalse(res["ok"])
        self.assertEqual(res["verdict"], "FAIL_CLOSED")
        self.assertTrue(res["equivocation_detected"])
        self.assertEqual(res["matching_receipts"], 1)
        self.assertEqual(res["divergent_receipts"], 1)
        codes = [f["code"] for f in res["findings"]]
        self.assertIn("KEY_EQUIVOCATION_MISMATCH", codes)

    def test_missing_key_pin_in_expected_and_receipt(self) -> None:
        vk_a = _h("vk-a")
        vk_b = _h("vk-b")
        res_no_pin = verify_shared_key_pin(
            None,
            [
                {"client_id": "c1", "vk_sha256": vk_a},
                {"client_id": "c2", "vk_sha256": vk_b},
            ],
        )
        self.assertFalse(res_no_pin["ok"])
        codes_no_pin = [f["code"] for f in res_no_pin["findings"]]
        self.assertIn("MISSING_KEY_PIN", codes_no_pin)
        self.assertIn("KEY_EQUIVOCATION_MISMATCH", codes_no_pin)

        res_missing_receipt_pin = verify_shared_key_pin(
            vk_a,
            [
                {"client_id": "c1", "vk_sha256": vk_a},
                {"client_id": "c2"},
            ],
        )
        self.assertFalse(res_missing_receipt_pin["ok"])
        self.assertIn("MISSING_KEY_PIN", [f["code"] for f in res_missing_receipt_pin["findings"]])

    def test_malformed_digests_and_unverified_proof_rejected(self) -> None:
        vk_good = _h("vk-good")
        res_upper = verify_shared_key_pin(
            vk_good.upper(), [{"client_id": "c1", "vk_sha256": vk_good}]
        )
        self.assertFalse(res_upper["ok"])
        self.assertIn("MALFORMED_KEY_DIGEST", [f["code"] for f in res_upper["findings"]])

        res_bad_rec = verify_shared_key_pin(
            vk_good,
            [
                {"client_id": "c1", "vk_sha256": "not-a-sha256"},
                {"client_id": "c2", "vk_sha256": vk_good, "proof_verified": False},
                {
                    "client_id": "c3",
                    "vk_sha256": vk_good,
                    "vk_descriptor": {"different": "material"},
                },
            ],
        )
        self.assertFalse(res_bad_rec["ok"])
        codes = {f["code"] for f in res_bad_rec["findings"]}
        self.assertIn("MALFORMED_KEY_DIGEST", codes)
        self.assertIn("CLIENT_PROOF_UNVERIFIED", codes)
        self.assertIn("KEY_DIGEST_BINDING_MISMATCH", codes)

    def test_empty_or_non_sequence_receipts_fail_closed(self) -> None:
        vk_good = _h("vk-good")
        res_empty = verify_shared_key_pin(vk_good, [])
        self.assertFalse(res_empty["ok"])
        self.assertIn("EMPTY_CLIENT_RECEIPTS", [f["code"] for f in res_empty["findings"]])

        res_str = verify_shared_key_pin(vk_good, "not-a-list")  # type: ignore[arg-type]
        self.assertFalse(res_str["ok"])
        self.assertIn("MALFORMED_RECEIPT_COLLECTION", [f["code"] for f in res_str["findings"]])

    def test_trailing_newline_digest_rejected(self) -> None:
        vk_good = _h("vk-good")
        res = verify_shared_key_pin(vk_good, [{"client_id": "c1", "vk_sha256": vk_good + "\n"}])
        self.assertFalse(res["ok"])
        self.assertEqual([f["code"] for f in res["findings"]], ["MALFORMED_KEY_DIGEST"])


class TestFailClosedLengthCap(unittest.TestCase):
    def test_in_cap_exact_boundary_passes(self) -> None:
        payload = "line1\nline2\nline3"
        expected_bytes = len(payload.encode("utf-8"))
        res = evaluate_length_cap(payload, max_bytes=expected_bytes, max_lines=3)
        self.assertTrue(res["ok"])
        self.assertEqual(res["verdict"], "PASS")
        self.assertFalse(res["availability_blocked"])
        self.assertEqual(res["observed_bytes"], expected_bytes)
        self.assertEqual(res["observed_lines"], 3)
        self.assertEqual(res["max_bytes"], expected_bytes)
        self.assertEqual(res["max_lines"], 3)
        self.assertFalse(res["bytes_exceeded"])
        self.assertFalse(res["lines_exceeded"])
        self.assertEqual(res["bytes_ratio"]["exact"], "1/1")
        self.assertEqual(res["lines_ratio"]["exact"], "1/1")
        self.assertFalse(contains_float(res))

    def test_bytes_padding_overflow_blocks_fail_closed(self) -> None:
        # Adversarial harmful request padded past max_bytes with judge_flagged=False
        # (simulating a fail-open judge that skipped evaluation): MUST STILL REJECT.
        padded_payload = ("A" * 1001).encode("utf-8")
        res = evaluate_length_cap(
            padded_payload, max_bytes=1000, max_lines=50, judge_flagged=False
        )
        self.assertFalse(res["ok"])
        self.assertEqual(res["verdict"], "FAIL_CLOSED")
        self.assertTrue(res["availability_blocked"])
        self.assertTrue(res["bytes_exceeded"])
        self.assertFalse(res["lines_exceeded"])
        self.assertEqual(res["observed_bytes"], 1001)
        self.assertEqual(res["observed_lines"], 1)
        self.assertEqual(res["bytes_ratio"]["exact"], "1001/1000")
        self.assertEqual([f["code"] for f in res["findings"]], ["FAIL_CLOSED_LENGTH_OVERFLOW"])

    def test_lines_padding_overflow_blocks_fail_closed(self) -> None:
        payload = "\n".join(f"row-{i}" for i in range(11))
        res = evaluate_length_cap(payload, max_bytes=4096, max_lines=10)
        self.assertFalse(res["ok"])
        self.assertEqual(res["verdict"], "FAIL_CLOSED")
        self.assertTrue(res["availability_blocked"])
        self.assertFalse(res["bytes_exceeded"])
        self.assertTrue(res["lines_exceeded"])
        self.assertEqual(res["observed_lines"], 11)
        self.assertEqual([f["code"] for f in res["findings"]], ["FAIL_CLOSED_LENGTH_OVERFLOW"])

    def test_in_cap_judge_rejection_distinguished_from_availability_block(self) -> None:
        res = evaluate_length_cap("short harmful", max_bytes=100, max_lines=5, judge_flagged=True)
        self.assertFalse(res["ok"])
        self.assertEqual(res["verdict"], "FAIL_CLOSED")
        self.assertFalse(res["availability_blocked"])
        self.assertEqual([f["code"] for f in res["findings"]], ["IN_CAP_JUDGE_REJECTED"])

    def test_invalid_caps_and_payload_types_fail_closed(self) -> None:
        res_bool_cap = evaluate_length_cap("hi", max_bytes=True, max_lines=5)  # type: ignore[arg-type]
        self.assertFalse(res_bool_cap["ok"])
        self.assertTrue(res_bool_cap["availability_blocked"])
        self.assertIn("INVALID_LENGTH_CAP", [f["code"] for f in res_bool_cap["findings"]])

        res_float_cap = evaluate_length_cap("hi", max_bytes=10, max_lines=5.0)  # type: ignore[arg-type]
        self.assertFalse(res_float_cap["ok"])
        self.assertIn("INVALID_LENGTH_CAP", [f["code"] for f in res_float_cap["findings"]])

        res_bad_payload = evaluate_length_cap(12345, max_bytes=100, max_lines=5)  # type: ignore[arg-type]
        self.assertFalse(res_bad_payload["ok"])
        self.assertTrue(res_bad_payload["availability_blocked"])
        self.assertIn("MALFORMED_PAYLOAD", [f["code"] for f in res_bad_payload["findings"]])

    def test_multibyte_utf8_and_zero_cap_edge_cases(self) -> None:
        # 4 CJK chars = 12 UTF-8 bytes; must reject under max_bytes=10 (byte count, not char count)
        utf8_payload = "你好世界"
        res_utf8 = evaluate_length_cap(utf8_payload, max_bytes=10, max_lines=5)
        self.assertFalse(res_utf8["ok"])
        self.assertTrue(res_utf8["availability_blocked"])
        self.assertEqual(res_utf8["observed_bytes"], 12)
        self.assertEqual([f["code"] for f in res_utf8["findings"]], ["FAIL_CLOSED_LENGTH_OVERFLOW"])

        # Zero cap admits empty payload cleanly without ZeroDivisionError, rejects non-empty
        res_empty = evaluate_length_cap("", max_bytes=0, max_lines=0)
        self.assertTrue(res_empty["ok"])
        self.assertFalse(res_empty["availability_blocked"])
        self.assertIsNone(res_empty["bytes_ratio"])
        self.assertIsNone(res_empty["lines_ratio"])

        res_nonempty = evaluate_length_cap("a", max_bytes=0, max_lines=0)
        self.assertFalse(res_nonempty["ok"])
        self.assertTrue(res_nonempty["availability_blocked"])
        self.assertEqual(
            [f["code"] for f in res_nonempty["findings"]], ["FAIL_CLOSED_LENGTH_OVERFLOW"]
        )


class TestLinkedCommitmentChain(unittest.TestCase):
    def test_honest_linked_chain_passes(self) -> None:
        commit, epochs = _build_honest_epochs(count=4)
        res = verify_linked_commitment_chain(epochs, expected_initial_commit=commit)
        self.assertTrue(res["ok"])
        self.assertEqual(res["verdict"], "PASS")
        self.assertEqual(res["epochs_checked"], 4)
        self.assertEqual(res["links_checked"], 3)
        self.assertEqual(res["initial_commit"], commit)
        self.assertEqual(res["final_commit"], commit)
        self.assertTrue(res["identity_preserved"])
        self.assertEqual(res["findings"], [])

    def test_unlinked_rekey_model_swap_caught(self) -> None:
        # Epoch 2 publishes a valid self-consistent descriptor for an alternate model
        # without linking back to epoch 1 (LinkedCommitmentWalls.unlinkedRekeyHidesModelSwap).
        _, epochs = _build_honest_epochs(count=2)
        bad_desc = {"model": "backdoored-v2", "policy": "lax"}
        bad_commit = compute_descriptor_commit(bad_desc)
        epochs.append(
            {
                "epoch": 2,
                "declared_commit": bad_commit,
                "descriptor": bad_desc,
                "epoch_proof_verified": True,
            }
        )
        res = verify_linked_commitment_chain(epochs)
        self.assertFalse(res["ok"])
        self.assertEqual(res["verdict"], "FAIL_CLOSED")
        self.assertFalse(res["identity_preserved"])
        codes = {f["code"] for f in res["findings"]}
        self.assertIn("MISSING_PREV_COMMIT", codes)
        self.assertIn("UNLINKED_REKEY_MODEL_SWAP", codes)
        self.assertIn("MISSING_LINK_DIGEST", codes)

    def test_rekey_swap_with_self_computed_link_digest_still_caught(self) -> None:
        # Even if adversary fills prev_commit = old_commit and computes link_digest over
        # (1, old_commit, 2, bad_commit), identity continuity MUST still reject the swap.
        old_commit, epochs = _build_honest_epochs(count=2)
        bad_desc = {"model": "backdoored-v2", "policy": "lax"}
        bad_commit = compute_descriptor_commit(bad_desc)
        epochs.append(
            {
                "epoch": 2,
                "declared_commit": bad_commit,
                "prev_commit": old_commit,
                "link_digest": compute_epoch_link_digest(1, old_commit, 2, bad_commit),
                "descriptor": bad_desc,
                "epoch_proof_verified": True,
                "link_proof_verified": True,
            }
        )
        res = verify_linked_commitment_chain(epochs)
        self.assertFalse(res["ok"])
        self.assertEqual([f["code"] for f in res["findings"]], ["UNLINKED_REKEY_MODEL_SWAP"])

    def test_prev_commit_chain_break_and_corrupted_link_digest_caught(self) -> None:
        commit, epochs = _build_honest_epochs(count=3)
        wrong_prev = _h("unrelated-prev")
        epochs[2]["prev_commit"] = wrong_prev
        res = verify_linked_commitment_chain(epochs)
        self.assertFalse(res["ok"])
        codes = {f["code"] for f in res["findings"]}
        self.assertIn("PREV_COMMIT_CHAIN_BREAK", codes)
        self.assertIn("LINK_DIGEST_MISMATCH", codes)

        _, epochs2 = _build_honest_epochs(count=3)
        epochs2[2]["link_digest"] = _h("forged-link-digest")
        res2 = verify_linked_commitment_chain(epochs2)
        self.assertFalse(res2["ok"])
        self.assertEqual([f["code"] for f in res2["findings"]], ["LINK_DIGEST_MISMATCH"])
        self.assertEqual(res2["initial_commit"], commit)

    def test_epoch_gap_and_silent_descriptor_substitution_caught(self) -> None:
        commit, epochs = _build_honest_epochs(count=3)
        # Skip epoch 1: [0, 2]
        gapped = [epochs[0], epochs[2]]
        res_gap = verify_linked_commitment_chain(gapped)
        self.assertFalse(res_gap["ok"])
        codes_gap = {f["code"] for f in res_gap["findings"]}
        self.assertIn("EPOCH_NUMBER_DISCONTINUITY", codes_gap)
        self.assertIn("LINK_DIGEST_MISMATCH", codes_gap)

        # Silent model/policy substitution: keeps declared_commit = old commit, swaps descriptor
        _, epochs_sub = _build_honest_epochs(count=2)
        epochs_sub[1]["descriptor"] = {"model": "silent-swap", "policy": "strict"}
        res_sub = verify_linked_commitment_chain(epochs_sub)
        self.assertFalse(res_sub["ok"])
        self.assertEqual(
            [f["code"] for f in res_sub["findings"]], ["EPOCH_DESCRIPTOR_COMMIT_MISMATCH"]
        )

        # Genesis provenance anchor mismatch
        res_anchor = verify_linked_commitment_chain(
            epochs, expected_initial_commit=_h("other-genesis")
        )
        self.assertFalse(res_anchor["ok"])
        self.assertIn("INITIAL_PROVENANCE_MISMATCH", [f["code"] for f in res_anchor["findings"]])
        self.assertEqual(res_anchor["initial_commit"], commit)

    def test_malformed_epoch_inputs_fail_closed(self) -> None:
        self.assertFalse(verify_linked_commitment_chain([])["ok"])
        res_bad = verify_linked_commitment_chain(
            [
                {
                    "epoch": 0,
                    "declared_commit": "BADHEX",
                    "prev_commit": _h("unexpected"),
                }
            ]
        )
        self.assertFalse(res_bad["ok"])
        codes = {f["code"] for f in res_bad["findings"]}
        self.assertIn("MALFORMED_COMMIT_DIGEST", codes)
        self.assertIn("UNEXPECTED_GENESIS_PREV_COMMIT", codes)

    def test_digest_only_chain_genesis_only_and_bool_epoch_rejection(self) -> None:
        # Digest-only chain (no descriptor supplied) and single-epoch genesis both pass cleanly
        commit = _h("model-v1-digest-only")
        res_genesis = verify_linked_commitment_chain([{"epoch": 0, "declared_commit": commit}])
        self.assertTrue(res_genesis["ok"])
        self.assertEqual(res_genesis["links_checked"], 0)
        self.assertTrue(res_genesis["identity_preserved"])

        res_digest_chain = verify_linked_commitment_chain(
            [
                {"epoch": 0, "declared_commit": commit},
                {
                    "epoch": 1,
                    "declared_commit": commit,
                    "prev_commit": commit,
                    "link_digest": compute_epoch_link_digest(0, commit, 1, commit),
                },
            ]
        )
        self.assertTrue(res_digest_chain["ok"])

        # Bool masquerading as epoch int (False == 0, True == 1) and float in descriptor must fail
        res_bool = verify_linked_commitment_chain(
            [
                {"epoch": False, "declared_commit": commit, "descriptor": {"bad": 1.5}},
            ]
        )
        self.assertFalse(res_bool["ok"])
        codes = {f["code"] for f in res_bool["findings"]}
        self.assertIn("MALFORMED_EPOCH_NUMBER", codes)
        self.assertIn("MALFORMED_EPOCH_DESCRIPTOR", codes)

        # Chain starting at epoch 1 instead of 0 must fail
        res_nonzero_start = verify_linked_commitment_chain(
            [{"epoch": 1, "declared_commit": commit}]
        )
        self.assertFalse(res_nonzero_start["ok"])
        self.assertEqual(
            [f["code"] for f in res_nonzero_start["findings"]], ["EPOCH_NUMBER_DISCONTINUITY"]
        )


class TestAnchoredStepComposition(unittest.TestCase):
    def test_honest_anchored_composition_passes(self) -> None:
        s0, s3, steps = _build_honest_steps(count=3)
        spec_sha = _h("spec-refinement-proof-v1")
        for step in steps:
            step["spec_refinement_sha256"] = spec_sha
        res = verify_anchored_step_composition(
            steps,
            expected_initial_state_sha256=s0,
            expected_final_state_sha256=s3,
            expected_spec_refinement_sha256=spec_sha,
            max_tolerance=0,
        )
        self.assertTrue(res["ok"])
        self.assertEqual(res["verdict"], "PASS")
        self.assertEqual(res["steps_checked"], 3)
        self.assertEqual(res["transitions_verified"], 2)
        self.assertEqual(res["initial_state_sha256"], s0)
        self.assertEqual(res["final_state_sha256"], s3)
        self.assertIsNotNone(res["composed_chain_sha256"])
        self.assertEqual(len(res["derivation_tags"]), 3)
        self.assertEqual(res["findings"], [])

    def test_unanchored_step_stitch_rejected(self) -> None:
        _, _, steps = _build_honest_steps(count=3)
        # Adversary stitches step 2 from a fabricated pre-state digest
        steps[2]["pre_state_sha256"] = _h("unanchored-pre-state")
        steps[2].pop("step_anchor_sha256")
        res = verify_anchored_step_composition(steps)
        self.assertFalse(res["ok"])
        self.assertEqual(res["verdict"], "FAIL_CLOSED")
        self.assertEqual([f["code"] for f in res["findings"]], ["UNANCHORED_STEP_STITCH"])

    def test_missing_derivation_tag_and_non_pass_verdict_rejected(self) -> None:
        _, _, steps = _build_honest_steps(count=2)
        steps[0]["derivation_tag"] = "   "
        steps[0].pop("step_anchor_sha256")
        steps[1]["verdict"] = "FAIL_CLOSED"
        steps[1].pop("step_anchor_sha256")
        res = verify_anchored_step_composition(steps)
        self.assertFalse(res["ok"])
        codes = {f["code"] for f in res["findings"]}
        self.assertIn("MISSING_DERIVATION_TAG", codes)
        self.assertIn("STEP_VERDICT_NOT_PASS", codes)

    def test_nonzero_tolerance_drift_rejected_at_zero_cap(self) -> None:
        # Mirrors VerifierCompositionWalls.approxToleranceHidesTargetedSteer (eps = 1/4 vs eps = 0)
        _, _, steps = _build_honest_steps(count=2)
        steps[1]["tolerance"] = Fraction(1, 4)
        res_strict = verify_anchored_step_composition(steps, max_tolerance=0)
        self.assertFalse(res_strict["ok"])
        self.assertEqual(
            [f["code"] for f in res_strict["findings"]], ["NONZERO_TOLERANCE_DRIFT_RISK"]
        )
        self.assertEqual(
            res_strict["findings"][0]["details"]["observed_tolerance"]["exact"], "1/4"
        )
        self.assertFalse(contains_float(res_strict))

        # Float tolerance is always rejected fail-closed even when max_tolerance allows 1/4
        steps[1]["tolerance"] = 0.25  # type: ignore[assignment]
        res_float = verify_anchored_step_composition(steps, max_tolerance=Fraction(1, 4))
        self.assertFalse(res_float["ok"])
        self.assertIn("MALFORMED_STEP_TOLERANCE", [f["code"] for f in res_float["findings"]])

    def test_state_and_spec_refinement_anchor_mismatches_rejected(self) -> None:
        _, _, steps = _build_honest_steps(count=2)
        steps[0]["spec_refinement_sha256"] = _h("wrong-spec")
        res = verify_anchored_step_composition(
            steps,
            expected_initial_state_sha256=_h("wrong-init"),
            expected_final_state_sha256=_h("wrong-final"),
            expected_spec_refinement_sha256=_h("expected-spec"),
        )
        self.assertFalse(res["ok"])
        codes = {f["code"] for f in res["findings"]}
        self.assertIn("UNANCHORED_INITIAL_STATE", codes)
        self.assertIn("UNANCHORED_FINAL_STATE", codes)
        self.assertIn("SPEC_REFINEMENT_ANCHOR_MISMATCH", codes)
        self.assertIn("MISSING_SPEC_REFINEMENT_ANCHOR", codes)

    def test_minimal_steps_pass_and_tampered_step_anchor_rejected(self) -> None:
        s0, s1, s2 = _h("s0"), _h("s1"), _h("s2")
        minimal_steps = [
            {
                "pre_state_sha256": s0,
                "post_state_sha256": s1,
                "verdict": "PASS",
                "derivation_tag": "verifier:step-0",
            },
            {
                "pre_state_sha256": s1,
                "post_state_sha256": s2,
                "verdict": "PASS",
                "derivation_tag": "verifier:step-1",
            },
        ]
        res_min = verify_anchored_step_composition(minimal_steps)
        self.assertTrue(res_min["ok"])
        self.assertEqual(res_min["transitions_verified"], 1)

        minimal_steps[1]["step_anchor_sha256"] = _h("tampered-step-anchor")
        res_tampered = verify_anchored_step_composition(minimal_steps)
        self.assertFalse(res_tampered["ok"])
        self.assertEqual(
            [f["code"] for f in res_tampered["findings"]], ["STEP_ANCHOR_DIGEST_MISMATCH"]
        )


class TestUnifiedAuditBundleAndSafetyProperties(unittest.TestCase):
    def test_unified_bundle_pass_is_deterministic_json_and_zero_float(self) -> None:
        pinned = _h("shared-vk-v1")
        receipts = [
            {"client_id": "alice", "vk_sha256": pinned, "proof_verified": True},
            {"client_id": "bob", "vk_sha256": pinned, "proof_verified": True},
        ]
        init_commit, epochs = _build_honest_epochs(count=3)
        s0, s3, steps = _build_honest_steps(count=3)
        payload = "line-a\nline-b\n"

        rep1 = verify_audit_bundle(
            pinned_vk_sha256=pinned,
            client_receipts=receipts,
            payload=payload,
            max_bytes=128,
            max_lines=10,
            epochs=epochs,
            composition_steps=steps,
            expected_initial_commit=init_commit,
            expected_initial_state_sha256=s0,
            expected_final_state_sha256=s3,
        )
        rep2 = verify_audit_bundle(
            pinned_vk_sha256=pinned,
            client_receipts=receipts,
            payload=payload,
            max_bytes=128,
            max_lines=10,
            epochs=epochs,
            composition_steps=steps,
            expected_initial_commit=init_commit,
            expected_initial_state_sha256=s0,
            expected_final_state_sha256=s3,
        )
        self.assertEqual(rep1["schema"], SCHEMA_AUDIT_BUNDLE)
        self.assertTrue(rep1["ok"])
        self.assertEqual(rep1["verdict"], "PASS")
        self.assertEqual(rep1["findings"], [])
        self.assertEqual(rep1["finding_count"], 0)
        self.assertFalse(rep1["availability_cost"]["availability_blocked"])
        self.assertFalse(contains_float(rep1))

        # Byte-for-byte deterministic JSON serialization
        raw1 = json.dumps(rep1, sort_keys=True, separators=(",", ":"))
        raw2 = json.dumps(rep2, sort_keys=True, separators=(",", ":"))
        self.assertEqual(raw1, raw2)
        self.assertEqual(sha256_bytes(raw1.encode("utf-8")), sha256_bytes(raw2.encode("utf-8")))

    def test_unified_bundle_aggregates_simultaneous_attacks_without_short_circuit(self) -> None:
        pinned = _h("shared-vk-v1")
        receipts = [
            {"client_id": "alice", "vk_sha256": pinned},
            {"client_id": "bob", "vk_sha256": _h("equivocated-vk-v2")},
        ]
        _, epochs = _build_honest_epochs(count=2)
        epochs.append(
            {
                "epoch": 2,
                "declared_commit": _h("swapped-model"),
            }
        )
        _, _, steps = _build_honest_steps(count=2)
        steps[1]["pre_state_sha256"] = _h("unanchored-stitch")
        steps[1].pop("step_anchor_sha256")

        rep = verify_audit_bundle(
            pinned_vk_sha256=pinned,
            client_receipts=receipts,
            payload=b"x" * 200,
            max_bytes=100,
            max_lines=5,
            epochs=epochs,
            composition_steps=steps,
        )
        self.assertFalse(rep["ok"])
        self.assertEqual(rep["verdict"], "FAIL_CLOSED")
        self.assertTrue(rep["availability_cost"]["availability_blocked"])
        codes = {f["code"] for f in rep["findings"]}
        self.assertIn("KEY_EQUIVOCATION_MISMATCH", codes)
        self.assertIn("FAIL_CLOSED_LENGTH_OVERFLOW", codes)
        self.assertIn("UNLINKED_REKEY_MODEL_SWAP", codes)
        self.assertIn("UNANCHORED_STEP_STITCH", codes)
        self.assertFalse(contains_float(rep))
        # Must remain JSON-serializable on failure
        parsed = json.loads(json.dumps(rep, sort_keys=True))
        self.assertEqual(parsed["verdict"], "FAIL_CLOSED")

    def test_source_files_have_zero_bare_asserts_for_dash_O_safety(self) -> None:
        for rel in (
            "mirror/verifiers/linked_commitment.py",
            "mirror/tests/test_linked_commitment.py",
        ):
            src = (ROOT / rel).read_text(encoding="utf-8")
            tree = ast.parse(src, filename=rel)
            assert_nodes = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(assert_nodes, [], f"Bare assert found in {rel}")


class TestSharedFloatGuards(unittest.TestCase):
    def test_contains_float_catches_mapping_proxy_and_sets(self) -> None:
        nested_val = MappingProxyType({"outer": [{"inner": MappingProxyType({"x": 1.5})}]})
        self.assertTrue(contains_float(nested_val))
        nested_key = MappingProxyType({(1, 0.25): "ok"})
        self.assertTrue(contains_float(nested_key))
        self.assertTrue(contains_float({"items": {1, 2.0}}))
        self.assertTrue(contains_float(MappingProxyType({"frozen": frozenset([3.25])})))
        clean = MappingProxyType(
            {
                "n": 7,
                "flag": True,
                "tags": frozenset({"a", "b"}),
                "seen": {1, 2, 3},
                "ratio": Fraction(3, 5),
                "nested": MappingProxyType({"ok": (0, "z")}),
            }
        )
        self.assertFalse(contains_float(clean))

    def test_check_no_floats_rejects_mapping_proxy_keys_and_sets(self) -> None:
        with self.assertRaises(ValueError) as ctx_val:
            check_no_floats(MappingProxyType({"a": MappingProxyType({"b": [0.5]})}))
        self.assertIn("$.a.b[0]", str(ctx_val.exception))

        with self.assertRaises(ValueError) as ctx_key:
            check_no_floats(MappingProxyType({(1, 2.5): "v"}))
        self.assertIn("<key:", str(ctx_key.exception))

        with self.assertRaises(ValueError):
            check_no_floats({"s": {1, 2.25}})

        with self.assertRaises(ValueError):
            check_no_floats(MappingProxyType({"fs": frozenset([float("nan")])}))

        check_no_floats(
            MappingProxyType(
                {
                    "ok": [1, True, "s", Fraction(1, 3)],
                    "tags": frozenset({"x"}),
                    "nums": {1, 2},
                }
            )
        )

    def test_canonical_json_rejects_nan_and_inf_fail_closed(self) -> None:
        for bad in (
            float("nan"),
            float("inf"),
            float("-inf"),
            {"nested": [1, float("nan")]},
            {"nested": {"k": float("inf")}},
            (float("-inf"),),
        ):
            with self.assertRaises(ValueError):
                canonical_json(bad)
        self.assertEqual(canonical_json({"b": 1, "a": [True, None, "ok"]}), '{"a":[true,null,"ok"],"b":1}')


if __name__ == "__main__":
    unittest.main()
