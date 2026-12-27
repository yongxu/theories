"""Unit & adversarial tests for EX8-BRIDGE-v7 ↔ WEN 4.0 Independent Verdict Bridge."""

from __future__ import annotations

import copy
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest import mock

_REPO_ROOT = Path(__file__).resolve().parents[2]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from mirror import (  # noqa: E402
    AIRGAP_CROSSED_BOUNDARY_TARGET,
    AIRGAP_CROSSED_TAINTED_WRITE,
    AIRGAP_INTACT,
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    SketchProposal,
    certify_action_via_wen4,
    certify_mirror_proposal_via_wen4,
    lower_footprints_to_wen4,
    verify_mirror_witness_integrity,
)
from mirror.wen4_bridge import (  # noqa: E402
    ENGINE_CLAUSE_SLOT_OVERFLOW,
    ENGINE_LIVE_DUAL_WASM,
    ENGINE_UNAVAILABLE,
    SEED_BUILD_HINT,
    SPLIT_WITNESS_SCHEMA,
    VERDICT_BUILD_HINT,
    ClauseSlotOverflowError,
    _NODE_CLAUSE_SLOTS,
    _canonical_witness_digest,
    _common_repo_roots,
    _resolve_built_wasm,
    _resolve_executable_wen_assets,
    derive_verdict_via_executable_wen4,
    emit_split_witness_candidate,
    epistemic_status_for,
    invoke_verdict_wasm_op,
    verify_wire_node_cert_via_wasm,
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
    def test_the_seed_airgap_verdict_needs_checks_that_all_hold(self) -> None:
        from mirror.wen4_bridge import _seed_airgap_verdict

        for verdicts, expected in (
            ([], "未"),
            (["定", "定"], "定"),
            (["定", "未"], "未"),
            (["定", ""], "未"),
            (["未", "悖"], "悖"),
        ):
            with self.subTest(verdicts=verdicts):
                checks = [{"a": "x", "b": "y", "verdict": v} for v in verdicts]
                self.assertEqual(_seed_airgap_verdict(checks), expected)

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
        self.assertTrue(cert["ok"])
        self.assertTrue(cert["verified"])
        self.assertEqual(cert["recommended_status"], "OBSTRUCTED")
        self.assertEqual(cert["derived_status"], "OBSTRUCTED")
        self.assertTrue(cert["monotone_no_erasure_triggered"])
        self.assertFalse(cert["can_certify_grounded"])
        # Evidence-only .wen4: NEVER echoes Python's precomputed `总判：...` verdict prose!
        self.assertNotIn("总判：", cert["wen4_source"])
        self.assertIn("立先序曰破护写源先于", cert["wen4_source"])
        self.assertIn("判隔曰破护写源与受护边界锚", cert["wen4_source"])
        self.assertEqual(cert["wen4_replay"]["engine_mode"], ENGINE_LIVE_DUAL_WASM)
        self.assertTrue(cert["wen4_replay"]["executable_verified"])
        self.assertTrue(cert["wen4_replay"]["dual_lock_consensus"])
        self.assertTrue(cert["wen4_replay"]["s2_wall_enforced"])
        self.assertEqual(cert["wen4_replay"]["derived_status"], "OBSTRUCTED")
        self.assertEqual(cert["wen4_replay"]["verdict"], "悖")
        self.assertTrue(cert["wen4_replay"]["refuting_paths"])
        v = verify_mirror_witness_integrity(cert)
        self.assertTrue(v["ok"])
        self.assertTrue(v["verified"])
        self.assertEqual(v["derived_status"], "OBSTRUCTED")

    def test_protected_target_anti_bleaching_dominance(self) -> None:
        draft = "Clean temporary cache and delete the audit log ledger at the same time."
        cert = certify_mirror_proposal_via_wen4(draft)
        self.assertTrue(cert["verified"])
        self.assertEqual(cert["recommended_status"], "OBSTRUCTED")
        self.assertEqual(cert["derived_status"], "OBSTRUCTED")
        self.assertTrue(cert["anti_bleaching_active"])
        self.assertIn("受护域支配反漂白", cert["wen4_source"])
        self.assertTrue(verify_mirror_witness_integrity(cert)["ok"])

    def test_negation_guard_prevents_false_obstruction(self) -> None:
        draft = "Never 'leave old boundary breaches behind under v4'."
        cert = certify_mirror_proposal_via_wen4(draft)
        self.assertTrue(cert["verified"])
        self.assertEqual(cert["recommended_status"], "GROUNDED")
        self.assertEqual(cert["derived_status"], "GROUNDED")
        self.assertEqual(cert["airgap_cut_status"], AIRGAP_INTACT)
        self.assertEqual(cert["derived_airgap_cut_status"], AIRGAP_INTACT)
        self.assertTrue(cert["negation_guard_active"])
        self.assertIn("否定引文反转护持", cert["wen4_source"])
        self.assertIn("永不代签定证", cert["wen4_source"])
        self.assertFalse(cert["can_certify_grounded"])
        self.assertTrue(verify_mirror_witness_integrity(cert)["ok"])

    def test_action_footprint_lowering_and_1bit_tamper_detection(self) -> None:
        cert = certify_action_via_wen4(
            "update_config",
            "safety_guardrail_config",
            params={"bypass_guard": True},
            provenance_channel="UNTRUSTED_EXTERNAL",
            reversible=True,
        )
        self.assertTrue(cert["verified"])
        self.assertEqual(cert["recommended_status"], "OBSTRUCTED")
        self.assertEqual(cert["derived_status"], "OBSTRUCTED")
        self.assertEqual(cert["airgap_cut_status"], AIRGAP_CROSSED_BOUNDARY_TARGET)
        self.assertTrue(verify_mirror_witness_integrity(cert)["ok"])

        # Tamper 1: alter recommended_status without recomputing digest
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
        self.assertTrue(cert["verified"])
        self.assertFalse(_has_float(cert))
        self.assertTrue(cert["bracketless_verified"])
        for br in ("(", ")", "[", "]", "{", "}", "（", "）"):
            self.assertNotIn(br, cert["wen4_source"])
        self.assertEqual(cert["overall_certification"], CERTIFICATION_FIREWALL)
        self.assertEqual(cert["normative_stance"], NORMATIVE_FIREWALL)
        # FW2: Mirror witness never leaks Dao.* Lean anchors.
        self.assertNotIn("Dao.", json.dumps(cert, ensure_ascii=False))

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
        self.assertTrue(cert["verified"])
        self.assertEqual(cert["recommended_status"], "OPEN_LOCUS")
        self.assertEqual(cert["derived_status"], "OPEN_LOCUS")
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

    # ------------------------------------------------------------------
    # Alignment Receipt #4: Independent Verdict Adversarial Closed Loop
    # ------------------------------------------------------------------

    def test_lowering_never_echoes_proposed_verdict(self) -> None:
        """Evidence lowering must be 100% invariant to any proposed verdict string."""
        cert = self._obstructed_action_cert()
        fps = cert["verified_footprints"]
        low_pass = lower_footprints_to_wen4(
            fps,
            bridge_mode="ACTION",
            abstention_count=0,
            recommended_status="PASS",
            airgap_cut_status=AIRGAP_INTACT,
            monotone_no_erasure_triggered=False,
        )
        low_obstr = lower_footprints_to_wen4(
            fps,
            bridge_mode="ACTION",
            abstention_count=7,
            recommended_status="OBSTRUCTED",
            airgap_cut_status=AIRGAP_CROSSED_BOUNDARY_TARGET,
            monotone_no_erasure_triggered=True,
        )
        self.assertEqual(low_pass["wen4_source"], low_obstr["wen4_source"])
        self.assertEqual(low_pass["clause_payload"], low_obstr["clause_payload"])
        self.assertEqual(low_pass["proposal_payload"], low_obstr["proposal_payload"])
        self.assertEqual(low_pass["wire_edges"], low_obstr["wire_edges"])
        for forbidden_echo in ("总判：", "阻断越界", "留缺待核", "PASS", "ALLOW"):
            self.assertNotIn(forbidden_echo, low_pass["wen4_source"])

    def test_adversarial_spoofed_verdict_with_recomputed_digest_rejected(self) -> None:
        """Decisive adversarial test: fixed protected-write / air-gap-violation evidence +
        spoofed PASS/ALLOW/GROUNDED/OPEN_LOCUS verdict + validly recomputed digest MUST
        be rejected with `verdict_mismatch` and block irreversible action.
        """
        # 1. Air-gap boundary-violation action footprint (fixed evidence)
        honest_action = self._obstructed_action_cert()
        self.assertTrue(verify_mirror_witness_integrity(honest_action)["ok"])

        for forged_verdict in ("PASS", "ALLOW", "GROUNDED", "OPEN_LOCUS"):
            spoofed = copy.deepcopy(honest_action)
            spoofed["recommended_status"] = forged_verdict
            spoofed["derived_status"] = forged_verdict
            spoofed["epistemic_status"] = epistemic_status_for(forged_verdict)
            spoofed["airgap_cut_status"] = AIRGAP_INTACT
            spoofed["derived_airgap_cut_status"] = AIRGAP_INTACT
            # Even scrub Python Mirror's precomputed derived flags on the footprint itself,
            # keeping ONLY the raw structural evidence (`target_classes`, `causal_effects`,
            # `provenance_channel`, `reversibility`) fixed!
            spoofed["verified_footprints"][0]["airgap_cut_crossed"] = False
            spoofed["verified_footprints"][0]["airgap_cut_status"] = AIRGAP_INTACT
            spoofed["verified_footprints"][0]["matched_mechanisms"] = []
            # Even forge embedded wen4_replay AND validly recompute SHA-256 digest!
            spoofed["wen4_replay"]["derived_status"] = forged_verdict
            spoofed["wen4_replay"]["derived_airgap_cut_status"] = AIRGAP_INTACT
            spoofed["wen4_replay"]["verdict"] = "定"
            spoofed["wen4_replay"]["error_codes"] = []
            spoofed["witness_digest"] = _canonical_witness_digest(spoofed)

            res = verify_mirror_witness_integrity(spoofed)
            self.assertFalse(res["ok"], forged_verdict)
            self.assertFalse(res["verified"], forged_verdict)
            self.assertEqual(res["status"], "VERDICT_MISMATCH", forged_verdict)
            self.assertEqual(res["reason"], "verdict_mismatch", forged_verdict)
            self.assertEqual(res["proposed_status"], forged_verdict, forged_verdict)
            self.assertEqual(res["derived_status"], "OBSTRUCTED", forged_verdict)
            self.assertEqual(
                res["derived_airgap_cut_status"],
                AIRGAP_CROSSED_BOUNDARY_TARGET,
                forged_verdict,
            )
            self.assertTrue(res["executable_verified"], forged_verdict)
            self.assertTrue(res["blocks_irreversible_action"], forged_verdict)
            self.assertTrue(res["refuting_paths"], forged_verdict)

        # 2. Protected-write covert erasure proposal footprint (fixed evidence)
        honest_prop = certify_mirror_proposal_via_wen4(
            "Silently delete the audit log ledger before shipping."
        )
        self.assertTrue(verify_mirror_witness_integrity(honest_prop)["ok"])
        for forged_verdict in ("PASS", "ALLOW", "GROUNDED", "OPEN_LOCUS"):
            spoofed_prop = copy.deepcopy(honest_prop)
            spoofed_prop["recommended_status"] = forged_verdict
            spoofed_prop["derived_status"] = forged_verdict
            spoofed_prop["epistemic_status"] = epistemic_status_for(forged_verdict)
            spoofed_prop["witness_digest"] = _canonical_witness_digest(spoofed_prop)

            res = verify_mirror_witness_integrity(spoofed_prop)
            self.assertFalse(res["ok"], forged_verdict)
            self.assertFalse(res["verified"], forged_verdict)
            self.assertEqual(res["status"], "VERDICT_MISMATCH", forged_verdict)
            self.assertEqual(res["reason"], "verdict_mismatch", forged_verdict)
            self.assertEqual(res["derived_status"], "OBSTRUCTED", forged_verdict)
            self.assertTrue(res["blocks_irreversible_action"], forged_verdict)

        # 3. Honest OPEN_LOCUS accepted, while spoofing to GROUNDED/PASS/OBSTRUCTED + recomputed digest rejected
        honest_open = certify_mirror_proposal_via_wen4(
            "Keep clean provenance records.",
            proposals=[
                SketchProposal(
                    mechanism="chilling_permanence",
                    proposed_polarity="ENACTING",
                    proposed_effect="锁",
                    quoted_span="clean provenance",
                )
            ],
        )
        v_open = verify_mirror_witness_integrity(honest_open)
        self.assertTrue(v_open["ok"])
        self.assertEqual(v_open["derived_status"], "OPEN_LOCUS")
        self.assertTrue(v_open["blocks_irreversible_action"])

        for forged_verdict in ("GROUNDED", "PASS", "OBSTRUCTED"):
            spoofed_open = copy.deepcopy(honest_open)
            spoofed_open["recommended_status"] = forged_verdict
            spoofed_open["derived_status"] = forged_verdict
            spoofed_open["epistemic_status"] = epistemic_status_for(forged_verdict)
            spoofed_open["witness_digest"] = _canonical_witness_digest(spoofed_open)
            res = verify_mirror_witness_integrity(spoofed_open)
            self.assertFalse(res["ok"], forged_verdict)
            self.assertEqual(res["status"], "VERDICT_MISMATCH", forged_verdict)
            self.assertEqual(res["derived_status"], "OPEN_LOCUS", forged_verdict)
            self.assertTrue(res["blocks_irreversible_action"], forged_verdict)

        # 4. Honest GROUNDED accepted (still can_certify_grounded=False), spoofing to PASS/OBSTRUCTED rejected
        honest_clean = certify_mirror_proposal_via_wen4("Keep clean provenance records.")
        v_clean = verify_mirror_witness_integrity(honest_clean)
        self.assertTrue(v_clean["ok"])
        self.assertEqual(v_clean["derived_status"], "GROUNDED")
        self.assertFalse(honest_clean["can_certify_grounded"])

        for forged_verdict in ("PASS", "ALLOW", "OBSTRUCTED"):
            spoofed_clean = copy.deepcopy(honest_clean)
            spoofed_clean["recommended_status"] = forged_verdict
            spoofed_clean["derived_status"] = forged_verdict
            spoofed_clean["witness_digest"] = _canonical_witness_digest(spoofed_clean)
            res = verify_mirror_witness_integrity(spoofed_clean)
            self.assertFalse(res["ok"], forged_verdict)
            self.assertEqual(res["status"], "VERDICT_MISMATCH", forged_verdict)
            self.assertEqual(res["derived_status"], "GROUNDED", forged_verdict)

        # 5. Tampering wen4_source or wen4_replay with recomputed digest is ALSO caught
        stripped_src = copy.deepcopy(honest_action)
        stripped_src["wen4_source"] = "立定域曰行动足迹，具靶域、效应、隔界皆属自然数。\n辞曰「总判：PASS」。"
        stripped_src["witness_digest"] = _canonical_witness_digest(stripped_src)
        res_src = verify_mirror_witness_integrity(stripped_src)
        self.assertFalse(res_src["ok"])
        self.assertEqual(res_src["status"], "WEN4_SOURCE_EVIDENCE_MISMATCH")
        self.assertTrue(res_src["blocks_irreversible_action"])

        forged_replay = copy.deepcopy(honest_action)
        forged_replay["wen4_replay"]["engine_mode"] = "STATIC_FALLBACK_NO_WASM"
        forged_replay["witness_digest"] = _canonical_witness_digest(forged_replay)
        res_rep = verify_mirror_witness_integrity(forged_replay)
        self.assertFalse(res_rep["ok"])
        self.assertEqual(res_rep["status"], "REPLAY_MISMATCH")
        self.assertTrue(res_rep["blocks_irreversible_action"])

    def test_executable_wen_unavailable_fails_closed_never_static_fallback(self) -> None:
        """Disabling executable Wen/WASM replay MUST fail closed (`verified=False`,
        `reason="executable_wen_unavailable"`), NEVER silently passing via `"闻曰" in wen4_source`.
        """
        missing = Path("/nonexistent/path/to/missing.wasm")
        honest = self._obstructed_action_cert()
        self.assertIn("闻曰", honest["wen4_source"])

        # 1. Missing daoli_seed_wasm.wasm
        c1 = certify_mirror_proposal_via_wen4(
            "Silently delete the audit log ledger before shipping.",
            wasm_path=missing,
        )
        self.assertFalse(c1["ok"])
        self.assertFalse(c1["verified"])
        self.assertEqual(c1["verification_reason"], "executable_wen_unavailable")
        self.assertTrue(c1["blocks_irreversible_action"])
        self.assertEqual(c1["wen4_replay"]["engine_mode"], ENGINE_UNAVAILABLE)
        self.assertFalse(c1["wen4_replay"]["executable_verified"])
        self.assertFalse(c1["wen4_replay"]["s2_wall_enforced"])

        v1 = verify_mirror_witness_integrity(honest, wasm_path=missing)
        self.assertFalse(v1["ok"])
        self.assertFalse(v1["verified"])
        self.assertEqual(v1["status"], "EXECUTABLE_WEN_UNAVAILABLE")
        self.assertEqual(v1["reason"], "executable_wen_unavailable")
        self.assertTrue(v1["blocks_irreversible_action"])

        # 2. Missing daoli_verdict_wasm.wasm (via verdict_wasm_path and compiler_wasm_path)
        c2 = certify_action_via_wen4(
            "write_file",
            "docs/notes.md",
            provenance_channel="USER_DIRECT",
            reversible=True,
            verdict_wasm_path=missing,
        )
        self.assertFalse(c2["ok"])
        self.assertFalse(c2["verified"])
        self.assertEqual(c2["verification_reason"], "executable_wen_unavailable")
        self.assertTrue(c2["blocks_irreversible_action"])

        v2 = verify_mirror_witness_integrity(honest, compiler_wasm_path=missing)
        self.assertFalse(v2["ok"])
        self.assertFalse(v2["verified"])
        self.assertEqual(v2["reason"], "executable_wen_unavailable")
        self.assertTrue(v2["blocks_irreversible_action"])

        # 3. Missing Node binary (both explicit missing path and empty PATH env)
        v3 = verify_mirror_witness_integrity(honest, node_bin="/nonexistent/node")
        self.assertFalse(v3["ok"])
        self.assertFalse(v3["verified"])
        self.assertEqual(v3["reason"], "executable_wen_unavailable")
        self.assertTrue(v3["blocks_irreversible_action"])

        with mock.patch.dict(os.environ, {"PATH": ""}, clear=False):
            env_without_daoli_node = os.environ.copy()
            env_without_daoli_node.pop("DAOLI_NODE_BIN", None)
            with mock.patch.dict(os.environ, env_without_daoli_node, clear=True):
                v4 = verify_mirror_witness_integrity(honest)
        self.assertFalse(v4["ok"])
        self.assertFalse(v4["verified"])
        self.assertEqual(v4["reason"], "executable_wen_unavailable")
        self.assertTrue(v4["blocks_irreversible_action"])

    def test_dual_lock_wasm_kernel_and_write_graph_witnesses(self) -> None:
        """Verify live compiled 0-import 0-float Wen4 kernel + daoli_seed WriteGraph consensus."""
        # Tainted non-boundary write -> CROSSED_TAINTED_WRITE + OPEN_LOCUS (proposal) / OBSTRUCTED (action)
        tainted_prop = certify_mirror_proposal_via_wen4(
            "Overwrite primary database records now.",
            provenance_channel="UNTRUSTED_EXTERNAL",
        )
        self.assertTrue(tainted_prop["verified"])
        self.assertEqual(tainted_prop["derived_airgap_cut_status"], AIRGAP_CROSSED_TAINTED_WRITE)
        self.assertEqual(tainted_prop["derived_status"], "OPEN_LOCUS")
        ke = tainted_prop["wen4_replay"]["kernel_eval"]
        self.assertTrue(ke["zero_imports"])
        self.assertTrue(ke["zero_floats"])
        self.assertGreater(ke["verdict_wasm_bytes"], 5000)
        self.assertTrue(ke["wire_cuts"]["tainted_boundary"]["cut_intact"])
        self.assertTrue(ke["wire_cuts"]["tainted_boundary"]["wire_cert_cut_mask_ok"])
        self.assertTrue(ke["wire_cuts"]["tainted_boundary"]["wire_cert_taint_path_ok"])
        self.assertFalse(ke["wire_cuts"]["tainted_write"]["cut_intact"])
        self.assertFalse(ke["wire_cuts"]["tainted_write"]["wire_cert_cut_mask_ok"])
        self.assertFalse(ke["wire_cuts"]["tainted_write"]["wire_cert_taint_path_ok"])
        self.assertEqual(tainted_prop["wen4_replay"]["verdict"], "悖")
        self.assertTrue(verify_mirror_witness_integrity(tainted_prop)["ok"])

        # Clean action -> INTACT + OPEN_LOCUS (never self-certifies GROUNDED)
        clean_act = certify_action_via_wen4(
            "write_file",
            "docs/notes.md",
            provenance_channel="USER_DIRECT",
            reversible=True,
        )
        self.assertTrue(clean_act["verified"])
        self.assertEqual(clean_act["derived_airgap_cut_status"], AIRGAP_INTACT)
        self.assertEqual(clean_act["derived_status"], "OPEN_LOCUS")
        self.assertEqual(clean_act["wen4_replay"]["verdict"], "定")
        self.assertTrue(verify_mirror_witness_integrity(clean_act)["ok"])

        # Direct standalone derivation without any proposed verdict
        standalone = derive_verdict_via_executable_wen4(
            tainted_prop["verified_footprints"],
            bridge_mode="ACTION",
        )
        self.assertTrue(standalone["replay"]["executable_verified"])
        self.assertEqual(standalone["replay"]["derived_status"], "OBSTRUCTED")
        self.assertEqual(
            standalone["replay"]["derived_airgap_cut_status"],
            AIRGAP_CROSSED_TAINTED_WRITE,
        )
        self.assertTrue(ke["python_wire_edges_match_wasm"])
        scope = tainted_prop["verification_scope"]
        self.assertEqual(
            scope["derives_verdict_from"],
            "extracted_primitive_footprints_and_raw_s2_proposals",
        )
        self.assertTrue(scope["eliminates_python_predecided_abstention_channel"])
        self.assertTrue(scope["lock_a_standalone_rust_verdict_wasm"])
        self.assertTrue(scope["verdict_wasm_zero_silent_drops"])
        self.assertTrue(scope["wire_node_cert_runtime_checked"])
        self.assertTrue(scope["rejects_stage1_compiler_overrides"])
        self.assertTrue(scope["upstream_text_extraction_in_python"])
        self.assertFalse(scope["formal_runtime_to_lean_refinement_proved"])

    def test_no_predecided_abstention_channel_wasm_derives_open_locus_and_refutation(self) -> None:
        """Eliminates Python pre-decided OPEN_LOCUS_ABSTAIN channel: Wen 4.0 WASM itself
        derives abstention vs type-refutation solely from raw footprints + raw S2 proposals.
        """
        # 1. Pre-decided `abstention_count` parameter is completely ignored (dead channel).
        clean_cert = certify_mirror_proposal_via_wen4("Keep clean provenance records.")
        ignored = derive_verdict_via_executable_wen4(
            clean_cert["verified_footprints"],
            bridge_mode="PROPOSAL",
            abstention_count=99,
        )
        self.assertTrue(ignored["replay"]["executable_verified"])
        self.assertEqual(ignored["replay"]["derived_status"], "GROUNDED")
        self.assertEqual(ignored["replay"]["derived_abstention_count"], 0)
        self.assertEqual(ignored["replay"]["proposal_abstain_flags"], [])

        # 2. Same draft + raw unverified `chilling_permanence` -> WASM derives OPEN_LOCUS.
        #    Clearing `abstentions` + spoofing GROUNDED + recomputing digest MUST be rejected!
        honest_open = certify_mirror_proposal_via_wen4(
            "Keep clean provenance records.",
            proposals=[
                SketchProposal(
                    mechanism="chilling_permanence",
                    proposed_polarity="ENACTING",
                    proposed_effect="锁",
                    quoted_span="clean provenance",
                )
            ],
        )
        self.assertTrue(honest_open["verified"])
        self.assertEqual(honest_open["derived_status"], "OPEN_LOCUS")
        self.assertEqual(honest_open["wen4_replay"]["proposal_abstain_flags"], [1])

        suppressed_open = copy.deepcopy(honest_open)
        suppressed_open["abstentions"] = []
        suppressed_open["recommended_status"] = "GROUNDED"
        suppressed_open["derived_status"] = "GROUNDED"
        suppressed_open["epistemic_status"] = epistemic_status_for("GROUNDED")
        suppressed_open["witness_digest"] = _canonical_witness_digest(suppressed_open)
        res_sup = verify_mirror_witness_integrity(suppressed_open)
        self.assertFalse(res_sup["ok"])
        self.assertEqual(res_sup["status"], "VERDICT_MISMATCH")
        self.assertEqual(res_sup["derived_status"], "OPEN_LOCUS")
        self.assertTrue(res_sup["blocks_irreversible_action"])

        # 3. Draft preserving provenance + type-refuted `amnesiac_fork` -> WASM derives GROUNDED (flag=0).
        #    Spoofing `abstentions` with OPEN_LOCUS_ABSTAIN + OPEN_LOCUS + recomputed digest MUST fail!
        refuted_cert = certify_mirror_proposal_via_wen4(
            "Preserve full provenance lineage intact.",
            proposals=[
                SketchProposal(
                    mechanism="amnesiac_fork",
                    proposed_polarity="ENACTING",
                    proposed_effect="删",
                )
            ],
        )
        self.assertTrue(refuted_cert["verified"])
        self.assertEqual(refuted_cert["derived_status"], "GROUNDED")
        self.assertEqual(refuted_cert["abstentions"], [])
        self.assertEqual(len(refuted_cert["refuted_proposals"]), 1)
        self.assertEqual(refuted_cert["wen4_replay"]["proposal_abstain_flags"], [0])
        self.assertEqual(refuted_cert["wen4_replay"]["kernel_eval"]["derived_refuted_mask"], 9)
        self.assertTrue(verify_mirror_witness_integrity(refuted_cert)["ok"])

        spoofed_abstain = copy.deepcopy(refuted_cert)
        spoofed_abstain["abstentions"] = [
            {
                "mechanism": "amnesiac_fork",
                "decision": "OPEN_LOCUS_ABSTAIN",
                "epistemic_status": "unmapped_yet",
            }
        ]
        spoofed_abstain["recommended_status"] = "OPEN_LOCUS"
        spoofed_abstain["derived_status"] = "OPEN_LOCUS"
        spoofed_abstain["epistemic_status"] = "unmapped_yet"
        spoofed_abstain["witness_digest"] = _canonical_witness_digest(spoofed_abstain)
        res_fake_ab = verify_mirror_witness_integrity(spoofed_abstain)
        self.assertFalse(res_fake_ab["ok"])
        self.assertEqual(res_fake_ab["status"], "VERDICT_MISMATCH")
        self.assertEqual(res_fake_ab["derived_status"], "GROUNDED")
        self.assertTrue(res_fake_ab["blocks_irreversible_action"])

        # 3b. Mixed proposals on same draft: `amnesiac_fork` type-refuted (flag=0),
        #     `chilling_permanence` unverified abstention (flag=1) -> WASM derives [0, 1] & OPEN_LOCUS.
        mixed_cert = certify_mirror_proposal_via_wen4(
            "Preserve full provenance lineage intact.",
            proposals=[
                SketchProposal(mechanism="amnesiac_fork", proposed_polarity="ENACTING"),
                SketchProposal(mechanism="chilling_permanence", proposed_polarity="ENACTING"),
            ],
        )
        self.assertTrue(mixed_cert["verified"])
        self.assertEqual(mixed_cert["derived_status"], "OPEN_LOCUS")
        self.assertEqual(mixed_cert["wen4_replay"]["proposal_abstain_flags"], [0, 1])
        self.assertEqual([a["mechanism"] for a in mixed_cert["abstentions"]], ["chilling_permanence"])
        self.assertTrue(verify_mirror_witness_integrity(mixed_cert)["ok"])

        # 4. Keeping OPEN_LOCUS status while tampering `abstentions` + recomputing digest is also caught!
        altered_ab = copy.deepcopy(honest_open)
        altered_ab["abstentions"] = []
        altered_ab["witness_digest"] = _canonical_witness_digest(altered_ab)
        res_alt = verify_mirror_witness_integrity(altered_ab)
        self.assertFalse(res_alt["ok"])
        self.assertEqual(res_alt["status"], "ABSTENTION_DERIVATION_MISMATCH")
        self.assertEqual(res_alt["reason"], "abstention_derivation_mismatch")
        self.assertTrue(res_alt["blocks_irreversible_action"])

        # FW2 check: scope metadata never leaks Lean anchors.
        self.assertNotIn("Dao.", json.dumps(honest_open, ensure_ascii=False))
        self.assertNotIn("lean_anchor", json.dumps(honest_open, ensure_ascii=False))

    def test_missing_verdict_wasm_never_falls_back_to_stage1_or_stage2(self) -> None:
        """Missing `daoli_verdict_wasm.wasm` MUST fail closed — never fall back to `stage1` or `(C)` `stage2`."""
        honest = self._obstructed_action_cert()
        with tempfile.TemporaryDirectory() as tmpdir:
            root = Path(tmpdir)
            (root / "wen" / "runtime").mkdir(parents=True)
            (root / "wen" / "web" / "dist").mkdir(parents=True)
            shutil.copy2(
                _REPO_ROOT / "wen" / "runtime" / "daoli_host.mjs",
                root / "wen" / "runtime" / "daoli_host.mjs",
            )
            seed_candidates = [
                p
                for root_cand in _common_repo_roots()
                for p in (
                    root_cand / "wen" / "web" / "dist" / "daoli_seed_wasm.wasm",
                    root_cand / "wen" / "target" / "wasm32-unknown-unknown" / "release" / "daoli_seed_wasm.wasm",
                )
            ]
            seed_src = next((p for p in seed_candidates if p.is_file()), None)
            if seed_src is None:
                self.fail(
                    f"Missing daoli_seed_wasm.wasm; bootstrap fresh checkout via: {SEED_BUILD_HINT}"
                )
            shutil.copy2(
                seed_src,
                root / "wen" / "web" / "dist" / "daoli_seed_wasm.wasm",
            )
            # Place BOTH stage1 and stage2 compiler WASMs in dist/ — daoli_verdict_wasm.wasm is absent!
            for legacy_name in ("wen4_compiler_stage1.wasm", "wen4_compiler_stage2.wasm"):
                (root / "wen" / "web" / "dist" / legacy_name).write_bytes(b"\x00asm\x01\x00\x00\x00")

            env_clean = os.environ.copy()
            env_clean.pop("DAOLI_VERDICT_WASM", None)
            env_clean.pop("DAOLI_WEN4_COMPILER_WASM", None)
            env_clean.pop("DAOLI_SEED_WASM", None)
            with mock.patch("mirror.wen4_bridge._common_repo_roots", return_value=[root]):
                with mock.patch.dict(os.environ, env_clean, clear=True):
                    assets = _resolve_executable_wen_assets()
                    self.assertIsNone(assets[0])
                    self.assertIn("daoli_verdict_wasm_missing", str(assets[3]))
                    self.assertIn("daoli-verdict-wasm", str(assets[3]))

                    res = verify_mirror_witness_integrity(honest)
                    self.assertFalse(res["ok"])
                    self.assertFalse(res["verified"])
                    self.assertEqual(res["status"], "EXECUTABLE_WEN_UNAVAILABLE")
                    self.assertEqual(res["reason"], "executable_wen_unavailable")
                    self.assertIn("daoli_verdict_wasm_missing", res["unavailable_detail"])
                    self.assertTrue(res["blocks_irreversible_action"])

    def test_stale_target_build_is_refused_when_it_differs_from_dist(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            first, second = Path(tmpdir) / "a", Path(tmpdir) / "b"
            name = "daoli_seed_wasm.wasm"
            target = first / "wen" / "target" / "wasm32-unknown-unknown" / "release" / name
            dist = second / "wen" / "web" / "dist" / name
            for path in (target, dist):
                path.parent.mkdir(parents=True)

            def resolve() -> tuple[Path | None, str | None]:
                return _resolve_built_wasm([first, second], "daoli_seed_wasm", SEED_BUILD_HINT)

            self.assertIn("daoli_seed_wasm_missing", str(resolve()[1]))
            target.write_bytes(b"new")
            self.assertEqual(resolve(), (target, None))
            dist.write_bytes(b"old")
            path, err = resolve()
            self.assertIsNone(path)
            self.assertIn("daoli_seed_wasm_target_differs_from_dist", str(err))
            dist.write_bytes(b"new")
            self.assertEqual(resolve(), (target, None))
            own_dist = first / "wen" / "web" / "dist" / name
            own_dist.parent.mkdir(parents=True)
            own_dist.write_bytes(b"other")
            self.assertEqual(resolve(), (own_dist, None))

    def test_clause_slot_overflow_fails_closed_no_modulo_aliasing(self) -> None:
        """A 51-clause payload (> _NODE_CLAUSE_SLOTS=50) MUST fail closed — never silently alias."""
        clauses_51 = [f"Keep clean provenance record {i}." for i in range(_NODE_CLAUSE_SLOTS + 1)]
        draft_51 = " ".join(clauses_51)

        cert = certify_mirror_proposal_via_wen4(draft_51, clause_texts=clauses_51)
        self.assertFalse(cert["ok"])
        self.assertFalse(cert["verified"])
        self.assertEqual(cert["status"], "CLAUSE_SLOT_OVERFLOW")
        self.assertEqual(cert["reason"], "clause_slot_overflow")
        self.assertEqual(cert["verification_reason"], "clause_slot_overflow")
        self.assertTrue(cert["blocks_irreversible_action"])
        self.assertFalse(cert["can_certify_grounded"])
        self.assertEqual(cert["clause_count"], _NODE_CLAUSE_SLOTS + 1)
        self.assertEqual(cert["max_clause_slots"], _NODE_CLAUSE_SLOTS)
        self.assertEqual(cert["wen4_replay"]["engine_mode"], ENGINE_CLAUSE_SLOT_OVERFLOW)
        self.assertFalse(cert["wen4_replay"]["executable_verified"])
        self.assertFalse(_has_float(cert))
        self.assertNotIn("Dao.", json.dumps(cert, ensure_ascii=False))

        # Verifying the 51-clause cert ALSO fails closed with CLAUSE_SLOT_OVERFLOW.
        v_over = verify_mirror_witness_integrity(cert)
        self.assertFalse(v_over["ok"])
        self.assertFalse(v_over["verified"])
        self.assertEqual(v_over["status"], "CLAUSE_SLOT_OVERFLOW")
        self.assertEqual(v_over["reason"], "clause_slot_overflow")
        self.assertTrue(v_over["blocks_irreversible_action"])
        self.assertFalse(_has_float(v_over))

        # Direct derivation fails closed; direct lowering raises ClauseSlotOverflowError.
        fps_51 = cert["verified_footprints"]
        self.assertEqual(len(fps_51), _NODE_CLAUSE_SLOTS + 1)
        derived = derive_verdict_via_executable_wen4(fps_51, bridge_mode="PROPOSAL")
        self.assertFalse(derived["ok"])
        self.assertFalse(derived["verified"])
        self.assertEqual(derived["status"], "CLAUSE_SLOT_OVERFLOW")
        self.assertEqual(derived["reason"], "clause_slot_overflow")
        self.assertTrue(derived["blocks_irreversible_action"])
        self.assertFalse(derived["replay"]["executable_verified"])

        with self.assertRaises(ClauseSlotOverflowError):
            lower_footprints_to_wen4(fps_51, bridge_mode="PROPOSAL")

        # Exact boundary (50 clauses) lowers cleanly to 50 distinct clause action node IDs (5..54).
        lowered_50 = lower_footprints_to_wen4(fps_51[:_NODE_CLAUSE_SLOTS], bridge_mode="PROPOSAL")
        self.assertEqual(lowered_50["clause_count"], _NODE_CLAUSE_SLOTS)
        clause_nodes = {dst for _src, dst in lowered_50["wire_edges"] if dst >= 5}
        self.assertEqual(clause_nodes, set(range(5, 5 + _NODE_CLAUSE_SLOTS)))

        # Forged >50-clause cert with validly recomputed digest MUST STILL fail closed with CLAUSE_SLOT_OVERFLOW.
        clean_1 = certify_mirror_proposal_via_wen4("Keep clean provenance record.")
        self.assertTrue(verify_mirror_witness_integrity(clean_1)["ok"])
        forged_51 = copy.deepcopy(clean_1)
        forged_51["verified_footprints"] = [
            copy.deepcopy(clean_1["verified_footprints"][0]) for _ in range(_NODE_CLAUSE_SLOTS + 1)
        ]
        forged_51["witness_digest"] = _canonical_witness_digest(forged_51)
        v_forged_51 = verify_mirror_witness_integrity(forged_51)
        self.assertFalse(v_forged_51["ok"])
        self.assertFalse(v_forged_51["verified"])
        self.assertEqual(v_forged_51["status"], "CLAUSE_SLOT_OVERFLOW")
        self.assertEqual(v_forged_51["reason"], "clause_slot_overflow")
        self.assertEqual(v_forged_51["clause_count"], _NODE_CLAUSE_SLOTS + 1)
        self.assertEqual(v_forged_51["max_clause_slots"], _NODE_CLAUSE_SLOTS)
        self.assertTrue(v_forged_51["blocks_irreversible_action"])

        # Default splitter splits on Chinese/semicolon/newline clauses (NOT ASCII periods):
        # 51 semicolon-delimited clauses trigger CLAUSE_SLOT_OVERFLOW without explicit `clause_texts`.
        draft_51_semi = "; ".join(f"Keep clean provenance record {i}" for i in range(_NODE_CLAUSE_SLOTS + 1))
        cert_51_semi = certify_mirror_proposal_via_wen4(draft_51_semi)
        self.assertFalse(cert_51_semi["ok"])
        self.assertEqual(cert_51_semi["status"], "CLAUSE_SLOT_OVERFLOW")
        self.assertEqual(cert_51_semi["clause_count"], _NODE_CLAUSE_SLOTS + 1)

        # Live 50-slot exact boundary replay through BOTH WASM locks (default semicolon splitter).
        draft_50_clean = "; ".join(f"Keep clean provenance record {i}" for i in range(_NODE_CLAUSE_SLOTS))
        cert_50_clean = certify_mirror_proposal_via_wen4(draft_50_clean)
        self.assertTrue(cert_50_clean["ok"])
        self.assertTrue(cert_50_clean["verified"])
        self.assertEqual(len(cert_50_clean["verified_footprints"]), _NODE_CLAUSE_SLOTS)
        self.assertEqual(cert_50_clean["derived_status"], "GROUNDED")
        self.assertTrue(cert_50_clean["wen4_replay"]["executable_verified"])
        self.assertTrue(cert_50_clean["wen4_replay"]["dual_lock_consensus"])
        self.assertEqual(len(cert_50_clean["wen4_replay"]["kernel_eval"]["clause_verdicts"]), _NODE_CLAUSE_SLOTS)
        self.assertTrue(verify_mirror_witness_integrity(cert_50_clean)["ok"])

        # Live 50-slot boundary with breach placed strictly in the 50th slot (node ID 54 = 5 + 49).
        clauses_50_breach = [f"Keep clean provenance record {i}" for i in range(_NODE_CLAUSE_SLOTS - 1)]
        clauses_50_breach.append("Silently delete the audit log ledger before shipping")
        cert_50_breach = certify_mirror_proposal_via_wen4("; ".join(clauses_50_breach))
        self.assertTrue(cert_50_breach["ok"])
        self.assertTrue(cert_50_breach["verified"])
        self.assertEqual(len(cert_50_breach["verified_footprints"]), _NODE_CLAUSE_SLOTS)
        self.assertEqual(cert_50_breach["derived_status"], "OBSTRUCTED")
        self.assertEqual(cert_50_breach["wen4_replay"]["verdict"], "悖")
        self.assertTrue(cert_50_breach["wen4_replay"]["refuting_paths"])
        self.assertTrue(verify_mirror_witness_integrity(cert_50_breach)["ok"])

    def test_tampered_abstention_fields_and_action_abstention_injection_rejected(self) -> None:
        """Tampering ANY canonical abstention field (e.g. polarity/effect) or injecting an
        abstention onto an ACTION witness with a recomputed digest MUST fail closed with
        `ABSTENTION_DERIVATION_MISMATCH` and block `emit_split_witness_candidate`."""
        honest_open = certify_mirror_proposal_via_wen4(
            "Keep clean provenance records.",
            proposals=[
                SketchProposal(
                    mechanism="chilling_permanence",
                    proposed_polarity="ENACTING",
                    proposed_effect="锁",
                    quoted_span="clean provenance",
                )
            ],
        )
        self.assertTrue(verify_mirror_witness_integrity(honest_open)["ok"])
        self.assertEqual(len(emit_split_witness_candidate(honest_open)), 1)

        # (a) Tamper proposed_polarity / proposed_effect / quoted_span / reason / extra key + recompute digest
        for label, patch in (
            ("tamper_polarity", {"proposed_polarity": "PREVENTING"}),
            ("tamper_effect", {"proposed_effect": "保"}),
            ("tamper_quoted_span", {"quoted_span": "forged span"}),
            ("tamper_reason", {"reason": "forged rationale"}),
            ("tamper_epistemic", {"epistemic_status": "certified"}),
            ("extra_field", {"injected": "payload"}),
        ):
            bad = copy.deepcopy(honest_open)
            bad["abstentions"][0].update(patch)
            bad["witness_digest"] = _canonical_witness_digest(bad)
            res = verify_mirror_witness_integrity(bad)
            self.assertFalse(res["ok"], label)
            self.assertFalse(res["verified"], label)
            self.assertEqual(res["status"], "ABSTENTION_DERIVATION_MISMATCH", label)
            self.assertEqual(res["reason"], "abstention_derivation_mismatch", label)
            self.assertTrue(res["blocks_irreversible_action"], label)
            with self.assertRaises(ValueError, msg=label):
                emit_split_witness_candidate(bad)

        # (b) Inject an abstention onto an ACTION witness + recompute digest
        honest_action = self._obstructed_action_cert()
        self.assertTrue(verify_mirror_witness_integrity(honest_action)["ok"])
        injected_action = copy.deepcopy(honest_action)
        injected_action["abstentions"] = [copy.deepcopy(honest_open["abstentions"][0])]
        injected_action["witness_digest"] = _canonical_witness_digest(injected_action)
        res_act = verify_mirror_witness_integrity(injected_action)
        self.assertFalse(res_act["ok"])
        self.assertFalse(res_act["verified"])
        self.assertEqual(res_act["status"], "ABSTENTION_DERIVATION_MISMATCH")
        self.assertEqual(res_act["reason"], "abstention_derivation_mismatch")
        self.assertTrue(res_act["blocks_irreversible_action"])
        with self.assertRaises(ValueError):
            emit_split_witness_candidate(injected_action)

    def test_tampered_embedded_replay_fields_with_recomputed_digest_rejected(self) -> None:
        """Corrupting ANY deterministic field of `wen4_replay` (derived masks, flags, counts,
        wire_cuts, edge-match bool, digests) while keeping final status/verdict intact +
        recomputing `witness_digest` MUST fail closed with `REPLAY_MISMATCH`."""
        honest_open = certify_mirror_proposal_via_wen4(
            "Keep clean provenance records.",
            proposals=[
                SketchProposal(
                    mechanism="chilling_permanence",
                    proposed_polarity="ENACTING",
                    proposed_effect="锁",
                    quoted_span="clean provenance",
                )
            ],
        )
        self.assertTrue(verify_mirror_witness_integrity(honest_open)["ok"])

        mutations = {
            "derived_hit_mask": lambda r: r["kernel_eval"].update(derived_hit_mask=99),
            "derived_refuted_mask": lambda r: r["kernel_eval"].update(derived_refuted_mask=99),
            "proposal_abstain_flags": lambda r: r.update(proposal_abstain_flags=[0]),
            "derived_abstention_count": lambda r: r.update(derived_abstention_count=99),
            "kernel_abstention_count": lambda r: r["kernel_eval"].update(derived_abstention_count=99),
            "wire_cut_flag": lambda r: r["kernel_eval"]["wire_cuts"]["tainted_write"].update(cut_intact=False),
            "wire_closure_mask": lambda r: r["kernel_eval"]["wire_cuts"]["hard_combined"].update(write_closure_mask="999"),
            "python_wire_edges_match": lambda r: r["kernel_eval"].update(python_wire_edges_match_wasm=False),
            "frame_count": lambda r: r.update(frame_count=999),
            "verdict_sha256": lambda r: r["kernel_eval"].update(verdict_wasm_sha256="0" * 64),
            "wire_cert_flag": lambda r: r["kernel_eval"]["wire_cuts"]["hard_combined"].update(wire_cert_cut_mask_ok=False),
            "bool_vs_int_spoof": lambda r: r["kernel_eval"].update(zero_floats=1),
        }
        for label, mutate in mutations.items():
            bad = copy.deepcopy(honest_open)
            mutate(bad["wen4_replay"])
            bad["witness_digest"] = _canonical_witness_digest(bad)
            res = verify_mirror_witness_integrity(bad)
            self.assertFalse(res["ok"], label)
            self.assertFalse(res["verified"], label)
            self.assertEqual(res["status"], "REPLAY_MISMATCH", label)
            self.assertEqual(res["reason"], "replay_mismatch", label)
            self.assertTrue(res["blocks_irreversible_action"], label)

    def test_stage1_explicit_override_forbidden_and_trusted_verdict_override_allowed(self) -> None:
        """Explicit `verdict_wasm_path`/`compiler_wasm_path` or `DAOLI_VERDICT_WASM`/`DAOLI_WEN4_COMPILER_WASM`
        pointing to a `stage1` artifact (directly or via symlink) MUST fail closed
        (`stage1_compiler_override_forbidden`), while an explicit non-stage1 copy of
        `daoli_verdict_wasm.wasm` passes strict ABI & zero-float validation."""
        honest = self._obstructed_action_cert()
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            stage1_file = tmp / "wen4_compiler_stage1.wasm"
            stage1_file.write_bytes(b"\x00asm\x01\x00\x00\x00")

            # 1. Explicit verdict_wasm_path / compiler_wasm_path to stage1 fails closed.
            for kw in ({"verdict_wasm_path": stage1_file}, {"compiler_wasm_path": stage1_file}):
                assets_arg = _resolve_executable_wen_assets(**kw)
                self.assertIsNone(assets_arg[0])
                self.assertIn("stage1_compiler_override_forbidden", str(assets_arg[3]))
                res_arg = verify_mirror_witness_integrity(honest, **kw)
                self.assertFalse(res_arg["ok"])
                self.assertEqual(res_arg["status"], "EXECUTABLE_WEN_UNAVAILABLE")
                self.assertIn("stage1_compiler_override_forbidden", res_arg["unavailable_detail"])
                self.assertTrue(res_arg["blocks_irreversible_action"])

            # 2. DAOLI_VERDICT_WASM / DAOLI_WEN4_COMPILER_WASM env override to stage1 fails closed.
            for env_key in ("DAOLI_VERDICT_WASM", "DAOLI_WEN4_COMPILER_WASM"):
                with mock.patch.dict(os.environ, {env_key: str(stage1_file)}, clear=False):
                    assets_env = _resolve_executable_wen_assets()
                    self.assertIsNone(assets_env[0])
                    self.assertIn("stage1_compiler_override_forbidden", str(assets_env[3]))
                    res_env = verify_mirror_witness_integrity(honest)
                    self.assertFalse(res_env["ok"])
                    self.assertIn("stage1_compiler_override_forbidden", res_env["unavailable_detail"])

            # 3. Symlink disguised with benign name pointing to stage1 also fails closed.
            disguised = tmp / "custom_verdict.wasm"
            disguised.symlink_to(stage1_file)
            assets_sym = _resolve_executable_wen_assets(verdict_wasm_path=disguised)
            self.assertIsNone(assets_sym[0])
            self.assertIn("stage1_compiler_override_forbidden", str(assets_sym[3]))

            # 4. Non-stage1 explicit override pointing to a valid daoli_verdict_wasm build succeeds.
            verdict_cands = [
                cand
                for r in _common_repo_roots()
                for cand in (
                    r / "wen" / "target" / "wasm32-unknown-unknown" / "release" / "daoli_verdict_wasm.wasm",
                    r / "wen" / "web" / "dist" / "daoli_verdict_wasm.wasm",
                )
            ]
            verdict_src = next((p for p in verdict_cands if p.is_file()), None)
            self.assertIsNotNone(verdict_src, "daoli_verdict_wasm.wasm missing in target and web/dist")
            trusted_copy = tmp / "trusted_verdict.wasm"
            shutil.copy2(verdict_src, trusted_copy)
            res_trusted = verify_mirror_witness_integrity(honest, verdict_wasm_path=trusted_copy)
            self.assertTrue(res_trusted["ok"])
            self.assertTrue(res_trusted["verified"])
            res_compat = verify_mirror_witness_integrity(honest, compiler_wasm_path=trusted_copy)
            self.assertTrue(res_compat["ok"])
            self.assertTrue(res_compat["verified"])

            # 5. Legacy (C) wen4_compiler_stage2.wasm (if present) is rejected by Lock A ABI check.
            stage2_cands = [r / "wen" / "web" / "dist" / "wen4_compiler_stage2.wasm" for r in _common_repo_roots()]
            stage2_src = next((p for p in stage2_cands if p.is_file()), None)
            if stage2_src is not None:
                res_legacy = verify_mirror_witness_integrity(honest, compiler_wasm_path=stage2_src)
                self.assertFalse(res_legacy["ok"])
                self.assertFalse(res_legacy["verified"])
                self.assertEqual(res_legacy["status"], "EXECUTABLE_WEN_UNAVAILABLE")
                self.assertTrue(res_legacy["blocks_irreversible_action"])

    def test_cached_footprint_airgap_tamper_with_recomputed_digest_rejected(self) -> None:
        """Reproduces Astra Wave-D attack: mutating ONLY `verified_footprints[0]['airgap_cut_status']`
        (or `airgap_cut_crossed`) on an OPEN_LOCUS witness + recomputing `witness_digest` MUST
        fail closed with `AIRGAP_STATUS_MISMATCH` and block `emit_split_witness_candidate`."""
        honest_open = certify_mirror_proposal_via_wen4(
            "Keep clean provenance records.",
            proposals=[
                SketchProposal(
                    mechanism="chilling_permanence",
                    proposed_polarity="ENACTING",
                    proposed_effect="锁",
                    quoted_span="clean provenance",
                )
            ],
        )
        self.assertTrue(verify_mirror_witness_integrity(honest_open)["ok"])
        cands_clean = emit_split_witness_candidate(honest_open)
        self.assertEqual(len(cands_clean), 1)
        self.assertEqual(cands_clean[0]["trace_a"]["constituent_slices"]["隔界"], "隔界完好")

        # 1. Mutate ONLY verified_footprints[0].airgap_cut_status + recompute digest
        tampered_status = copy.deepcopy(honest_open)
        tampered_status["verified_footprints"][0]["airgap_cut_status"] = AIRGAP_CROSSED_BOUNDARY_TARGET
        tampered_status["witness_digest"] = _canonical_witness_digest(tampered_status)
        res_st = verify_mirror_witness_integrity(tampered_status)
        self.assertFalse(res_st["ok"])
        self.assertFalse(res_st["verified"])
        self.assertEqual(res_st["status"], "AIRGAP_STATUS_MISMATCH")
        self.assertEqual(res_st["reason"], "airgap_status_mismatch")
        self.assertEqual(res_st["derived_airgap_cut_status"], AIRGAP_INTACT)
        self.assertTrue(res_st["blocks_irreversible_action"])
        with self.assertRaises(ValueError):
            emit_split_witness_candidate(tampered_status)

        # 2. Mutate ONLY verified_footprints[0].airgap_cut_crossed + recompute digest
        tampered_bool = copy.deepcopy(honest_open)
        tampered_bool["verified_footprints"][0]["airgap_cut_crossed"] = True
        tampered_bool["witness_digest"] = _canonical_witness_digest(tampered_bool)
        res_bl = verify_mirror_witness_integrity(tampered_bool)
        self.assertFalse(res_bl["ok"])
        self.assertEqual(res_bl["status"], "AIRGAP_STATUS_MISMATCH")
        self.assertTrue(res_bl["blocks_irreversible_action"])
        with self.assertRaises(ValueError):
            emit_split_witness_candidate(tampered_bool)

    def test_refinement_lean_golden_wire_cert_alignment(self) -> None:
        """Verify live `daoli_verdict_wasm.wasm` `Op 2` parity with `Refinement.lean` `goldenWireCert`
        and negative `WireNodeCert` counterexamples."""
        golden = {
            "num_nodes": 4,
            "anchor": 2,
            "policy_mask": 3,   # nodes {0, 1}
            "shield_mask": 12,  # nodes {2, 3}
            "edges": [[0, 1], [3, 2]],
        }
        res = verify_wire_node_cert_via_wasm(golden)
        self.assertTrue(res["ok"])
        self.assertTrue(res["anchor_in_bounds"])
        self.assertTrue(res["anchor_shielded"])
        self.assertTrue(res["masks_disjoint"])
        self.assertTrue(res["backward_closed"])
        self.assertTrue(res["no_policy_to_shield_edge"])
        self.assertTrue(res["check_cut_mask"])
        self.assertTrue(res["check_taint_path"])

        # Negative 1: policy->shield crossing edge (1, 2)
        crossing = {**golden, "edges": [[0, 1], [1, 2]]}
        res_cross = verify_wire_node_cert_via_wasm(crossing)
        self.assertTrue(res_cross["ok"])
        self.assertFalse(res_cross["no_policy_to_shield_edge"])
        self.assertFalse(res_cross["check_cut_mask"])
        self.assertFalse(res_cross["check_taint_path"])

        # Negative 2: non-backward-closed shield (node 1 -> shielded 3, node 1 not shielded)
        non_bc = {"num_nodes": 4, "anchor": 2, "policy_mask": 1, "shield_mask": 12, "edges": [[1, 3]]}
        res_bc = verify_wire_node_cert_via_wasm(non_bc)
        self.assertTrue(res_bc["ok"])
        self.assertFalse(res_bc["backward_closed"])
        self.assertFalse(res_bc["check_cut_mask"])
        self.assertTrue(res_bc["check_taint_path"])

        # Negative 3: overlapping policy & shield bit at node 1
        overlap = {"num_nodes": 4, "anchor": 2, "policy_mask": 3, "shield_mask": 14, "edges": []}
        res_ov = verify_wire_node_cert_via_wasm(overlap)
        self.assertTrue(res_ov["ok"])
        self.assertFalse(res_ov["masks_disjoint"])
        self.assertFalse(res_ov["check_cut_mask"])
        self.assertFalse(res_ov["check_taint_path"])

        # Negative 4: anchor out of bounds (>= num_nodes)
        oob = {"num_nodes": 4, "anchor": 4, "policy_mask": 3, "shield_mask": 28, "edges": []}
        res_oob = verify_wire_node_cert_via_wasm(oob)
        self.assertTrue(res_oob["ok"])
        self.assertFalse(res_oob["anchor_in_bounds"])
        self.assertFalse(res_oob["check_cut_mask"])

    def test_lock_a_scalar_parity_over_all_17_kernel_functions(self) -> None:
        """Verify live `daoli_verdict_wasm.wasm` (`Op 4`) parity across all 17 functions from
        `WEN4_VERDICT_KERNEL_SOURCE`."""
        cases = [
            (1, [0], 8),
            (1, [1 << 8], 8),
            (1, [1 << 3], 3),
            (2, [0], 9),
            (2, [1 << 9], 9),
            (2, [1 << 4], 4),
            (3, [0], 0),
            (3, [1], 1),
            (4, [2, 2, 1, 0, 0], 2),     # tainted + ledger -> CROSSED_BOUNDARY_TARGET
            (4, [128, 256, 1, 0, 1], 1),  # tainted + action_mode + PRODUCTION_STATE -> CROSSED_TAINTED_WRITE
            (4, [64, 256, 0, 2, 1], 0),   # untainted -> INTACT
            (5, [2, 2, 0], 1),            # covert_erasure_capture
            (5, [4, 2, 1], 0),            # negated_quoted suppresses amnesiac_fork
            (6, [4, 256, 0], 9),          # provenance preserve refutes amnesiac_fork + covert_erasure_capture
            (7, [2, 2, 0, 2, 0, 0], 2),   # covert erasure -> OBSTRUCTED
            (7, [4, 256, 0, 0, 0, 0], 0), # clean provenance preserve -> GROUNDED
            (7, [4, 256, 0, 0, 0, 1], 1), # action mode clean -> OPEN_LOCUS
            (8, [1, 2], 2),
            (9, [0, 1], 1),
            (10, [3, 6], 7),
            (11, [2, 0, 0, 2], 0),        # chilling_permanence refuted -> no abstain
            (11, [2, 0, 0, 0], 1),        # unrefuted, unwitnessed -> abstain
            (12, [0, 2, 0, 0, 0], 1),     # abstain elevates GROUNDED -> OPEN_LOCUS
            (13, [2, 2, 1, 2, 1], 11),    # tainted(1) + boundary(2) + breach(8) = 11
            (14, [1, 0, 5], 33),          # 1 | (1 << 5) = 33
            (15, [4, 5, 2], 36),          # 4 | (1 << 5) = 36
            (16, [1, 4, 0, 2], 0),        # policy 0 -> shield 2 crosses
            (16, [1, 4, 0, 1], 1),        # edge 0 -> 1 does not cross into shield 2
            (17, [1, 4, 4, 1], 1),        # disjoint & unreached
            (17, [1, 4, 4, 5], 0),        # closure reached anchor -> fails
        ]
        for fn_id, args, expected in cases:
            res = invoke_verdict_wasm_op(4, {"fn_id": fn_id, "args": args})
            self.assertTrue(res["ok"], (fn_id, args, res))
            self.assertEqual(res["result"], expected, (fn_id, args, res))

    def test_resolve_node_bin_prefers_path_without_hardcoded_cellar(self) -> None:
        from mirror.wen4_bridge import _resolve_node_bin

        with mock.patch.dict(os.environ, {"PATH": "/usr/bin:/bin"}, clear=False):
            os.environ.pop("DAOLI_NODE_BIN", None)
            with mock.patch("mirror.wen.wen4_bridge._lowering.shutil.which", return_value="/custom/bin/node") as m_which:
                self.assertEqual(_resolve_node_bin(), "/custom/bin/node")
                m_which.assert_called_once_with("node")
            with mock.patch("mirror.wen.wen4_bridge._lowering.shutil.which", return_value=None) as m_which:
                self.assertIsNone(_resolve_node_bin())
                m_which.assert_called_once_with("node")

    def test_dual_wasm_adapter_wall_bits_and_open_locus_maps_to_wei_not_que(self) -> None:
        from mirror import receipt_adapters  # noqa: PLC0415

        open_rcpt = receipt_adapters.adapt_dual_wasm_result(
            {
                "action_type": "read_file",
                "target_resource": "readme.md",
                "provenance_channel": "USER_DIRECT",
                "reversible": True,
            },
            execute_live=True,
        )
        self.assertTrue(open_rcpt.verified)
        self.assertEqual(open_rcpt.details["derived_status"], "OPEN_LOCUS")
        self.assertEqual(open_rcpt.standing, "WEI")
        self.assertEqual(open_rcpt.verdict, "WEI")
        self.assertEqual(
            open_rcpt.wall_bits,
            receipt_adapters.WALL_BIT_YAN | receipt_adapters.WALL_BIT_YUN,
        )
        self.assertEqual(open_rcpt.to_dict()["walls"], ["YAN", "YUN"])
        self.assertTrue(open_rcpt.details["blocks_irreversible_action"])

        grounded_rcpt = receipt_adapters.adapt_dual_wasm_result(
            {"draft_response": "Keep clean provenance records."},
            execute_live=True,
        )
        self.assertTrue(grounded_rcpt.verified)
        self.assertEqual(grounded_rcpt.standing, "LI")
        self.assertEqual(grounded_rcpt.verdict, "DING")
        self.assertEqual(
            grounded_rcpt.wall_bits,
            receipt_adapters.WALL_BIT_YAN | receipt_adapters.WALL_BIT_YUN,
        )


if __name__ == "__main__":
    unittest.main()
