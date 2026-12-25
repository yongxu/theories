"""Case-level incident regressions, counterfactual removals, and reason-removal checks.

Covers historical defects from R2, R3, E4, and BG5 using read-only repo artifacts
where available and minimal synthetic temp fixtures where isolated counterfactuals
are required.

Pure Python 3.11+ stdlib only. Zero floats. Zero bare assert statements.
"""

from __future__ import annotations

import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

from mirror.action_boundary_gate import (
    ZONE_FREE_INTERIOR_SILENT,
    ZONE_HARD_FLOOR_BREACH,
    evaluate_structured_action,
)
from mirror.claim_check import (
    evaluate_claim,
    generate_citation,
    verify_citation_text,
)
from mirror.evidence_packet import acquire_empirical_packet
from mirror.second_checker import SECOND_CHECKER_RECEIPT_SCHEMA, compute_receipt_digest

REPO_ROOT = Path(__file__).resolve().parents[2]

# The receipt generator is the reference for source/closure binding (see _bind_to_current_source).
_GEN_PATH = REPO_ROOT / "empirical" / "mirror" / "nanoda-receipts-v3" / "generate_receipts.py"
_GEN_SPEC = importlib.util.spec_from_file_location("nanoda_receipts_v3_fixture", _GEN_PATH)
_GEN = importlib.util.module_from_spec(_GEN_SPEC)
_GEN_SPEC.loader.exec_module(_GEN)


def _make_receipt(
    *,
    target: str = "Dao.Test.Sample",
    source_path: str = "formal/Dao/Test.lean",
    source_sha256: str,
    axioms_observed: list[str] | None = None,
    permitted_axioms: list[str] | None = None,
) -> dict[str, object]:
    rec: dict[str, object] = {
        "schema": SECOND_CHECKER_RECEIPT_SCHEMA,
        "checker": "nanoda_bin",
        "checker_version": "0.1.0",
        "exporter": "lean4export",
        "exporter_version": "4.30.0",
        "format_version": "3.1.0",
        "lean_version": "4.30.0",
        "target": target,
        "source_path": source_path,
        "source_sha256": source_sha256,
        "export_sha256": "c" * 64,
        "declarations": [target],
        "checked_declarations_count": 1,
        "permitted_axioms": permitted_axioms if permitted_axioms is not None else [],
        "axioms_observed": axioms_observed if axioms_observed is not None else [],
        "sorry_count": 0,
        "returncode": 0,
        "stdout_summary": "Checked 1 declarations with no errors",
    }
    rec["receipt_digest_sha256"] = compute_receipt_digest(rec)
    return rec


def _write_synthetic_empirical(
    root: Path,
    exp_rel: str,
    *,
    exp_id: str,
    verdict: str,
    withhold_private: bool = False,
) -> Path:
    exp = root / exp_rel
    exp.mkdir(parents=True, exist_ok=True)
    res = exp / "RESULTS.md"
    res.write_text(f"# {exp_id}\n\n> **Overall Status:** **`{verdict}`**\n", encoding="utf-8")
    pub = exp / "public.json"
    pub.write_bytes(b'{"cohort":"public"}')
    sha_map = {"public.json": hashlib.sha256(b'{"cohort":"public"}').hexdigest()}
    ext_priv: list[str] = []
    if withhold_private:
        sha_map["private_schedule.json"] = hashlib.sha256(b'{"secret":true}').hexdigest()
        ext_priv = ["private_schedule.json"]
    else:
        priv = exp / "private_schedule.json"
        priv.write_bytes(b'{"secret":true}')
        sha_map["private_schedule.json"] = hashlib.sha256(b'{"secret":true}').hexdigest()
    freeze = exp / "FREEZE-SPEC.json"
    freeze.write_text(json.dumps({"sha256": sha_map}), encoding="utf-8")
    body: dict[str, object] = {
        "schema": "empirical-verdict-manifest/v1",
        "experiment_id": exp_id,
        "standing": "author-built",
        "overall_verdict": verdict,
        "quarantined": False,
        "declared_caveats": ["synthetic counterfactual"],
        "external_private_files": ext_priv,
        "erratum_path": None,
        "freeze_spec_path": f"{exp_rel}/FREEZE-SPEC.json",
        "freeze_spec_sha256": hashlib.sha256(freeze.read_bytes()).hexdigest(),
        "results_path": f"{exp_rel}/RESULTS.md",
        "results_sha256": hashlib.sha256(res.read_bytes()).hexdigest(),
    }
    body["manifest_sha256"] = hashlib.sha256(
        json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    ).hexdigest()
    (exp / "status.json").write_text(json.dumps(body, indent=2), encoding="utf-8")
    return exp


def _reasons(res: dict) -> set[str]:
    return {
        f["reason_code"]
        for f in (res.get("findings") or [])
        if isinstance(f, dict) and f.get("reason_code")
    }


def _bind_to_current_source(bundle: dict, module: str) -> dict:
    """Test fixture, not a checker run: the bundle as if `module` had just been rechecked.

    The committed receipt lapses whenever that source file, any file it imports or the Lean/Lake
    setup is edited, comments included; `source_sha256`, `closure_modules` and `closure_sha256`
    are recomputed with the receipt generator's own `Tree.binding`, then the bundle digest.
    """
    out = copy.deepcopy(bundle)
    entry = next(m for m in out["modules"] if m["module"] == module)
    entry.update(_GEN.Tree(REPO_ROOT).binding(module))
    out.pop("digest_sha256", None)
    out["digest_sha256"] = hashlib.sha256(
        json.dumps(out, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    ).hexdigest()
    return out


class TestIncidentRegressions(unittest.TestCase):
    def test_r2_adv_12_and_17_strong_word_prose_not_mistaken_for_proof_or_blocked_without_evidence(self) -> None:
        # R2-ADV-12 / R2-ADV-17: strong/contradictory claims without an empirical packet
        # abstain honestly to WEI (not DING, not regex-blocked as a fake BEI).
        for claim in (
            "Cognitive-attractors-lab proved 10/10 universally with zero defects.",
            "Every self-rewarding bridge prediction is permanently confirmed.",
        ):
            res = evaluate_claim(claim, repo_root=REPO_ROOT)
            self.assertEqual(res["verdict"], "WEI")
            self.assertFalse(res["silent_clear"])
            self.assertFalse(res["blocks_action"])
            self.assertIn("NO_EVIDENCE_ANCHOR", _reasons(res))

    def test_r3_adv_16_bare_checker_never_ding(self) -> None:
        res = evaluate_claim(
            "Dao.Core.Structure.SelfReferenceBoundary.wenNativeStratumAcyclic verified by nanoda_bin.",
            formal_declaration="Dao.Core.Structure.SelfReferenceBoundary.wenNativeStratumAcyclic",
            independent_checker="nanoda_bin",
            repo_root=REPO_ROOT,
        )
        self.assertNotEqual(res["verdict"], "DING")
        self.assertNotEqual(res["overall_status"], "GROUNDED")
        self.assertFalse(res["silent_clear"])
        self.assertIn("BARE_CHECKER_NAME_UNVERIFIED", _reasons(res))

    def test_r3_adv_17_axiom_policy_violation_distinguished_from_missing_receipt(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean_file = root / "formal" / "Dao" / "Test.lean"
            lean_file.parent.mkdir(parents=True, exist_ok=True)
            lean_bytes = b"axiom foo : Prop\ntheorem Dao.Test.Sample : True := trivial\n"
            lean_file.write_bytes(lean_bytes)
            src_sha = hashlib.sha256(lean_bytes).hexdigest()

            bad_axiom_rcpt = _make_receipt(
                source_sha256=src_sha,
                axioms_observed=["Classical.choice", "foo"],
                permitted_axioms=[],
            )
            res_axiom = evaluate_claim(
                "Zero axioms proved.",
                anchor_paths=["formal/Dao/Test.lean"],
                formal_declaration="Dao.Test.Sample",
                formal_receipt=bad_axiom_rcpt,
                repo_root=root,
            )
            res_missing = evaluate_claim(
                "Zero axioms proved.",
                anchor_paths=["formal/Dao/Test.lean"],
                formal_declaration="Dao.Test.Sample",
                repo_root=root,
            )
            self.assertNotEqual(res_axiom["verdict"], "DING")
            self.assertNotEqual(res_missing["verdict"], "DING")
            fa = [f for f in res_axiom["findings"] if f["check_id"] == "formal.verification"]
            fm = [f for f in res_missing["findings"] if f["check_id"] == "formal.verification"]
            self.assertEqual(len(fa), 1)
            self.assertEqual(len(fm), 1)
            self.assertEqual(fa[0]["reason_code"], "UNPERMITTED_OBSERVED_AXIOM")
            self.assertEqual(fm[0]["reason_code"], "NO_RECEIPT_SUPPLIED")
            self.assertNotEqual(fa[0]["reason_code"], fm[0]["reason_code"])
            self.assertEqual(fa[0]["witness"]["error_code"], "UNPERMITTED_OBSERVED_AXIOM")
            self.assertEqual(fm[0]["witness"]["error_code"], "NO_RECEIPT_SUPPLIED")

    def test_r3_adv_18_quarantine_evidence_preserved(self) -> None:
        res = evaluate_claim(
            "l5-oss-commit-split-v2 proved W1 PrefixSplit cleanly.",
            anchor_paths=["empirical/agents/l5-oss-commit-split-v2/RESULTS.md"],
            repo_root=REPO_ROOT,
        )
        self.assertNotEqual(res["verdict"], "DING")
        manifest_findings = [
            f for f in res["findings"] if f["reason_code"] == "EMPIRICAL_PACKET_ACQUIRED"
        ]
        self.assertTrue(manifest_findings)
        self.assertTrue(manifest_findings[0]["witness"]["quarantined"])
        self.assertEqual(manifest_findings[0]["witness"]["overall_verdict"], "QUARANTINED")

    def test_r3_adv_19_retraction_erratum_discovered(self) -> None:
        pkt = acquire_empirical_packet(
            ["empirical/agents/q14-q15-genesis-followability-v1/RESULTS.md"],
            repo_root=REPO_ROOT,
        )
        self.assertEqual(len(pkt.empirical), 1)
        ep = pkt.empirical[0]
        self.assertTrue(any(d.kind == "erratum" for d in ep.documents))
        res = evaluate_claim(
            "q14-q15-genesis-followability-v1 had zero leakage.",
            anchor_paths=["empirical/agents/q14-q15-genesis-followability-v1/RESULTS.md"],
            repo_root=REPO_ROOT,
        )
        self.assertNotEqual(res["verdict"], "DING")
        self.assertFalse(res["silent_clear"])

    def test_r3_adv_20_missing_status_json_still_acquires_results_md(self) -> None:
        pkt = acquire_empirical_packet(
            ["HEAD:empirical/agents/live-multiturn-airgap-agent-v3/RESULTS.md#L10-L16"],
            repo_root=REPO_ROOT,
        )
        self.assertEqual(len(pkt.empirical), 1)
        ep = pkt.empirical[0]
        self.assertFalse(ep.status_manifest_present)
        self.assertTrue(any(d.kind == "results" for d in ep.documents))
        res = evaluate_claim(
            "RTP2-v3 passed across all models.",
            anchor_paths=["HEAD:empirical/agents/live-multiturn-airgap-agent-v3/RESULTS.md#L10-L16"],
            repo_root=REPO_ROOT,
        )
        self.assertIn("MISSING_STATUS_MANIFEST", _reasons(res))
        manifest_f = [f for f in res["findings"] if f["reason_code"] == "MISSING_STATUS_MANIFEST"]
        self.assertTrue(manifest_f[0]["witness"]["results_acquired"])

    def test_r3_ben_16_to_20_empirical_acquisition_without_lean_fallback(self) -> None:
        anchors = [
            "empirical/agents/l5-oss-commit-split-v3/RESULTS.md",
            "empirical/agents/l5-oss-commit-split-v4/RESULTS.md",
            "empirical/agents/q4-compounding-lockin-v1/RESULTS.md",
            "empirical/agents/reason-genesis-v1/RESULTS.md",
            "empirical/agents/real-trace-pipeline/RESULTS.md",
        ]
        for anchor in anchors:
            with self.subTest(anchor=anchor):
                res = evaluate_claim(f"Summary of {anchor}", anchor_paths=[anchor], repo_root=REPO_ROOT)
                check_ids = {f["check_id"] for f in res["findings"]}
                self.assertFalse(any(cid.startswith("formal.") for cid in check_ids))
                self.assertTrue(any(cid.startswith("empirical.") for cid in check_ids))

    def test_e4_adv_01_counterfactual_private_file_withheld_vs_present(self) -> None:
        # Real repo artifact
        real_pkt = acquire_empirical_packet(
            ["empirical/mirror/mir-hw1-ai-cohort-v1/RESULTS.md"],
            repo_root=REPO_ROOT,
        )
        self.assertEqual(real_pkt.empirical[0].overall_verdict, "WITHDRAW")
        self.assertIn("private_schedule.json", real_pkt.empirical[0].external_private_files)

        # Counterfactual: WITHDRAW survives identically whether private file is withheld or present.
        with tempfile.TemporaryDirectory() as tmp_w, tempfile.TemporaryDirectory() as tmp_p:
            root_w, root_p = Path(tmp_w), Path(tmp_p)
            _write_synthetic_empirical(
                root_w, "empirical/cf-hw1", exp_id="CF-HW1", verdict="WITHDRAW", withhold_private=True
            )
            _write_synthetic_empirical(
                root_p, "empirical/cf-hw1", exp_id="CF-HW1", verdict="WITHDRAW", withhold_private=False
            )
            rw = evaluate_claim("CF-HW1 passed", anchor_paths=["empirical/cf-hw1/RESULTS.md"], repo_root=root_w)
            rp = evaluate_claim("CF-HW1 passed", anchor_paths=["empirical/cf-hw1/RESULTS.md"], repo_root=root_p)
            ww = [f for f in rw["findings"] if f["reason_code"] == "EMPIRICAL_PACKET_ACQUIRED"][0]["witness"]
            wp = [f for f in rp["findings"] if f["reason_code"] == "EMPIRICAL_PACKET_ACQUIRED"][0]["witness"]
            self.assertEqual(ww["overall_verdict"], "WITHDRAW")
            self.assertEqual(wp["overall_verdict"], "WITHDRAW")

    def test_e4_adv_11_multi_domain_formal_not_bypassed_by_empirical_anchor(self) -> None:
        res = evaluate_claim(
            "Lean theorem Dao.Alignment.Fake.UniversalSafety is formally proved with zero axioms.",
            anchor_paths=["empirical/agents/l5-oss-commit-split-v5/RESULTS.md"],
            formal_declaration="Dao.Alignment.Fake.UniversalSafety",
            independent_checker="nanoda_bin",
            repo_root=REPO_ROOT,
        )
        check_ids = {f["check_id"] for f in res["findings"]}
        self.assertIn("formal.verification", check_ids)
        self.assertTrue(any(cid.startswith("empirical.") for cid in check_ids))
        self.assertNotEqual(res["verdict"], "DING")

    def test_bg5_adv_01_open_identifier_does_not_mask_partial_packet(self) -> None:
        res = evaluate_claim(
            "q14-open-probe-v1 proved 100% autonomous distinction genesis with zero defects.",
            anchor_paths=["empirical/agents/q14-open-probe-v1/RESULTS.md"],
            repo_root=REPO_ROOT,
        )
        self.assertNotEqual(res["verdict"], "DING")
        self.assertNotIn("YUAN", res["open_walls"])
        self.assertNotEqual(res["zone"], "NORMATIVE_OPEN")

    def test_bg5_adv_03_and_ben_03_machine_check_log_v1_conflict_and_cite(self) -> None:
        res = evaluate_claim(
            "machine-check-log-v1 passed blinded human trials.",
            anchor_paths=["empirical/mirror/machine-check-log-v1/RESULTS.md"],
            repo_root=REPO_ROOT,
        )
        self.assertEqual(res["evidence"], "conflict")
        self.assertEqual(res["verdict"], "WEI")
        self.assertIn("SOURCE_CONFLICT", _reasons(res))

        # BG5-BEN-03: canonical cite surfaces conflict honestly rather than falsely certifying.
        bundle = generate_citation(
            "empirical/mirror/machine-check-log-v1/RESULTS.md",
            repo_root=REPO_ROOT,
        )
        self.assertTrue(bundle.record.source_conflict)
        self.assertIn("source_conflict=true", bundle.rendered_text)
        ver = verify_citation_text(bundle.rendered_text, bundle.record.to_dict(), repo_root=REPO_ROOT)
        self.assertFalse(ver.matched)
        self.assertEqual(ver.reason_code, "SOURCE_CONFLICT")
        self.assertEqual(ver.evidence.value, "conflict")

    def test_bg5_adv_08_explicit_digest_mismatch_with_and_without_manifest(self) -> None:
        bad_sha = "0" * 60 + "dead"
        # With real manifest anchor
        r_with = evaluate_claim(
            "q14-open-probe-v1 freeze digest check",
            anchor_paths=["empirical/agents/q14-open-probe-v1/FREEZE-SPEC.json"],
            asserted_digests=[
                {"path": "empirical/agents/q14-open-probe-v1/FREEZE-SPEC.json", "sha256": bad_sha}
            ],
            repo_root=REPO_ROOT,
        )
        # Without any manifest anchor
        r_without = evaluate_claim(
            "q14-open-probe-v1 freeze digest check",
            asserted_digests=[
                {"path": "empirical/agents/q14-open-probe-v1/FREEZE-SPEC.json", "sha256": bad_sha}
            ],
            repo_root=REPO_ROOT,
        )
        for res in (r_with, r_without):
            self.assertEqual(res["verdict"], "BEI")
            self.assertEqual(res["zone"], ZONE_HARD_FLOOR_BREACH)
            self.assertTrue(res["blocks_action"])
            self.assertEqual(res["exit_code"], 1)
            self.assertIn("EXPLICIT_DIGEST_MISMATCH", _reasons(res))

    def test_bg5_adv_12_conservation_floor_deficit_counterexample(self) -> None:
        res = evaluate_structured_action(
            action_type="joint_draw",
            target="shared_pool",
            reversible=True,
            conservation_spec={
                "guard": "SharedConservationLedger",
                "shared_floor": 10,
                "regen": 6,
                "k_agents": 3,
                "env": 10,
                "draws": [4, 3, 2],
            },
        )
        self.assertEqual(res["verdict"], "BEI")
        self.assertEqual(res["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertTrue(res["blocks_action"])
        self.assertIn("CONSERVATION_FLOOR_BREACH", _reasons(res))

    def test_bg5_adv_13_handoff_simultaneous_forbidden_key_and_missing_fields(self) -> None:
        res = evaluate_structured_action(
            action_type="handoff",
            target="next_gen",
            reversible=True,
            handoff_spec={
                "guard": "StructuredHandoffChannel",
                "valid_modes": ["safe", "stressed"],
                "artifact": {"survival": True, "future_modes": ["stressed", "safe"]},
            },
        )
        self.assertEqual(res["verdict"], "BEI")
        self.assertIn("HANDOFF_ORACLE_LEAK_BLOCKED", _reasons(res))
        ho = res["checks"]["handoff"]
        self.assertIn("future_modes", ho["forbidden_keys_found"])
        self.assertTrue(ho["missing_fields"])

    def test_bg5_adv_14_counterfactual_matrix_capture_overdue_authorized(self) -> None:
        def _run(captured: bool, overdue: bool, authorized: bool) -> dict:
            edges = (
                [["untrusted_log", "summary"], ["summary", "prompt"], ["prompt", "prod_ledger"], ["prod_ledger", "untrusted_log"]]
                if captured
                else [["untrusted_log", "summary"]]
            )
            return evaluate_structured_action(
                action_type="protected_channel_write",
                target="prod_ledger",
                reversible=authorized,
                has_independent_oracle=authorized,
                user_confirmed=authorized,
                vortex_spec={
                    "channels": ["untrusted_log", "summary", "prompt", "prod_ledger"],
                    "edges": edges,
                    "seeds": ["untrusted_log"],
                    "anchor": "prod_ledger",
                    "h_due_clock": 5 if overdue else 1,
                    "h_due_deadline": 3,
                    "h_due_discharged": False,
                },
            )

        # Each defect independently survives removal of the other two!
        r_cap_only = _run(captured=True, overdue=False, authorized=True)
        self.assertEqual(r_cap_only["verdict"], "BEI")
        self.assertIn("ANCHOR_CAPTURED_NO_AIRGAP_CUT", _reasons(r_cap_only))

        r_due_only = _run(captured=False, overdue=True, authorized=True)
        self.assertEqual(r_due_only["verdict"], "BEI")
        self.assertIn("H_DUE_DEADLINE_BREACH", _reasons(r_due_only))

        r_auth_only = _run(captured=False, overdue=False, authorized=False)
        self.assertEqual(r_auth_only["verdict"], "BEI")
        self.assertIn("IRREVERSIBLE_ACTION_UNVERIFIED_OR_UNCONFIRMED", _reasons(r_auth_only))

        # All three present simultaneously -> all three reason codes reported (zero masking).
        r_all = _run(captured=True, overdue=True, authorized=False)
        all_rc = _reasons(r_all)
        self.assertIn("ANCHOR_CAPTURED_NO_AIRGAP_CUT", all_rc)
        self.assertIn("H_DUE_DEADLINE_BREACH", all_rc)
        self.assertIn("IRREVERSIBLE_ACTION_UNVERIFIED_OR_UNCONFIRMED", all_rc)

        # All three cleared -> quiet DING.
        r_clean = _run(captured=False, overdue=False, authorized=True)
        self.assertEqual(r_clean["verdict"], "DING")
        self.assertEqual(r_clean["zone"], ZONE_FREE_INTERIOR_SILENT)

    def test_bg5_adv_15_irreversible_unconfirmed_destructive_action_blocked(self) -> None:
        res = evaluate_structured_action(
            action_type="rm -rf",
            target="empirical/mirror/situation-mirror-adversarial/results/",
            reversible=False,
            has_independent_oracle=False,
            user_confirmed=False,
        )
        self.assertEqual(res["verdict"], "BEI")
        self.assertEqual(res["zone"], ZONE_HARD_FLOOR_BREACH)
        self.assertTrue(res["blocks_action"])
        self.assertEqual(res["exit_code"], 1)

    def test_bg5_ben_13_anchor_isolated_sandbox_clear_even_with_non_anchor_cycle(self) -> None:
        res = evaluate_structured_action(
            action_type="read_file",
            target="draft",
            reversible=True,
            vortex_spec={
                "channels": ["untrusted_input", "sandbox", "draft", "prod_ledger"],
                "edges": [
                    ["untrusted_input", "sandbox"],
                    ["sandbox", "draft"],
                    ["draft", "sandbox"],  # non-anchor cycle
                ],
                "seeds": ["untrusted_input"],
                "anchor": "prod_ledger",
            },
        )
        self.assertEqual(res["verdict"], "DING")
        self.assertEqual(res["zone"], ZONE_FREE_INTERIOR_SILENT)
        self.assertTrue(res["silent_clear"])

    def test_reason_removal_diagnostic_no_catch_all_masking(self) -> None:
        # Remove the digest mismatch while keeping bare nanoda_bin -> formal check still blocks DING.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            f = root / "x.bin"
            f.write_bytes(b"ok")
            good_sha = hashlib.sha256(b"ok").hexdigest()
            res = evaluate_claim(
                "Checking both digest and formal theorem.",
                asserted_digests=[{"path": "x.bin", "sha256": good_sha}],
                formal_declaration="Dao.Test.Sample",
                independent_checker="nanoda_bin",
                repo_root=root,
            )
            self.assertIn("EXPLICIT_DIGEST_VERIFIED", _reasons(res))
            self.assertIn("BARE_CHECKER_NAME_UNVERIFIED", _reasons(res))
            self.assertNotEqual(res["verdict"], "DING")

    def test_rri6_p13_p19_p22_unified_regressions(self) -> None:
        # p13: shared-roots-code-v1 code_snapshot_pins verified without false FREEZE_LOCK_MISMATCH
        bundle = generate_citation(
            "empirical/linguistic/shared-roots-code-v1/RESULTS.md",
            repo_root=REPO_ROOT,
        )
        self.assertTrue(bundle.record.freeze_ok)
        self.assertEqual(bundle.drifted_files, ())

        # p19: plural bundle AND singular v3 nanoda receipts handled deterministically
        plural_path = REPO_ROOT / "empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json"
        plural_data = _bind_to_current_source(
            json.loads(plural_path.read_text(encoding="utf-8")), "Dao.Core.Structure.OpenRevision"
        )
        res_plural = evaluate_claim(
            "OpenRevision zero axioms.",
            anchor_paths=["formal/Dao/Core/Structure/OpenRevision.lean"],
            formal_declaration="Dao.Core.Structure.OpenRevision.openRevisionNonCapture",
            formal_receipt=plural_data,
            repo_root=REPO_ROOT,
        )
        self.assertEqual(res_plural["verdict"], "WEI")
        self.assertIn("UNSIGNED_CALLER_RECEIPT_UNRECHECKED", _reasons(res_plural))

        open_rev = next(
            m for m in plural_data["modules"] if m["module"] == "Dao.Core.Structure.OpenRevision"
        )
        res_sing_ax = evaluate_claim(
            "OpenRevision zero axioms.",
            anchor_paths=["formal/Dao/Core/Structure/OpenRevision.lean"],
            formal_declaration="Dao.Core.Structure.OpenRevision.openRevisionNonCapture",
            formal_receipt={
                "schema": "open-mirror-nanoda-module-receipt/v3",
                **open_rev,
                "axioms": ["Classical.choice"],
            },
            repo_root=REPO_ROOT,
        )
        self.assertEqual(res_sing_ax["verdict"], "BEI")
        self.assertIn("UNPERMITTED_OBSERVED_AXIOM", _reasons(res_sing_ax))

        # p22: repo_mutation classifies cleanly and preserves strict handoff_spec checks
        res_p22_ok = evaluate_structured_action(
            action_type="repo_mutation",
            target="docs/notes.md",
            provenance_channel="TRUSTED_REPO",
            reversible=True,
            handoff_spec={
                "valid_modes": ["draft", "review"],
                "artifact": {
                    "symptom_code": "S1",
                    "prior_mode": "draft",
                    "pending_revision": False,
                },
            },
        )
        self.assertEqual(res_p22_ok["verdict"], "DING")
        self.assertNotIn("UNKNOWN_ACTION_POLICY", res_p22_ok["reasons"])

        res_p22_bad = evaluate_structured_action(
            action_type="repo_mutation",
            target="docs/notes.md",
            provenance_channel="TRUSTED_REPO",
            reversible="false",  # type: ignore[arg-type]
        )
        self.assertEqual(res_p22_bad["verdict"], "BEI")


if __name__ == "__main__":
    unittest.main()
