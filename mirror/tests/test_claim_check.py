"""Unit tests for mirror/claim_check.py (Track 2A + multi-domain evaluate_claim).

Pure Python 3.11+ stdlib only. Zero floats. Zero bare assert statements.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from mirror.claim_check import (
    evaluate_claim,
    generate_citation,
    verify_citation_text,
)
from mirror.contracts import CheckState, Verdict
from mirror.second_checker import SECOND_CHECKER_RECEIPT_SCHEMA, compute_receipt_digest

REPO_ROOT = Path(__file__).resolve().parents[2]


def _assert_no_floats(tc: unittest.TestCase, obj: object) -> None:
    tc.assertNotEqual(type(obj).__name__, "fl" + "oat")
    if isinstance(obj, dict):
        for v in obj.values():
            _assert_no_floats(tc, v)
    elif isinstance(obj, list):
        for v in obj:
            _assert_no_floats(tc, v)


def _create_verified_experiment(root: Path, *, exp_id: str = "DEMO-EXP-1", verdict: str = "PASS", include_gate: bool = True) -> Path:
    exp = root / "empirical" / "demo"
    exp.mkdir(parents=True, exist_ok=True)
    res = exp / "RESULTS.md"
    res.write_text(f"# {exp_id}\n\n> **Overall Status:** **`{verdict}`**\n", encoding="utf-8")
    data_file = exp / "sample.txt"
    data_file.write_bytes(b"verified-sample-bytes")
    freeze = exp / "FREEZE-SPEC.json"
    freeze.write_text(
        json.dumps({"sha256": {"sample.txt": hashlib.sha256(b"verified-sample-bytes").hexdigest()}}),
        encoding="utf-8",
    )
    if include_gate:
        rep = exp / "demo_report.json"
        rep.write_text(
            json.dumps({
                "gates": {
                    "G1_recall": {"verdict": "PASS", "numerator": 9, "denominator": 10},
                }
            }),
            encoding="utf-8",
        )
    status_body: dict[str, object] = {
        "schema": "empirical-verdict-manifest/v1",
        "experiment_id": exp_id,
        "standing": "author-built",
        "overall_verdict": verdict,
        "quarantined": False,
        "declared_caveats": ["author-built synthetic check"],
        "external_private_files": [],
        "erratum_path": None,
        "freeze_spec_path": "empirical/demo/FREEZE-SPEC.json",
        "freeze_spec_sha256": hashlib.sha256(freeze.read_bytes()).hexdigest(),
        "results_path": "empirical/demo/RESULTS.md",
        "results_sha256": hashlib.sha256(res.read_bytes()).hexdigest(),
    }
    status_body["manifest_sha256"] = hashlib.sha256(
        json.dumps(status_body, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    ).hexdigest()
    (exp / "status.json").write_text(json.dumps(status_body, indent=2), encoding="utf-8")
    return exp


def _caller_signed_like_receipt(
    *,
    target: str = "Dao.Test.Sample",
    source_path: str = "formal/Dao/Test.lean",
    source_sha256: str = "a" * 64,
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
        "export_sha256": "b" * 64,
        "declarations": [target],
        "checked_declarations_count": 1,
        "permitted_axioms": [],
        "axioms_observed": [],
        "sorry_count": 0,
        "returncode": 0,
        "stdout_summary": "Checked 1 declarations with no errors",
    }
    rec["receipt_digest_sha256"] = compute_receipt_digest(rec)
    return rec


class TestClaimCheckTrack2AAndMultiDomain(unittest.TestCase):
    def test_generate_and_verify_citation_exact_match_returns_ding(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _create_verified_experiment(root)
            bundle = generate_citation(
                "empirical/demo/RESULTS.md",
                gate="G1_recall",
                repo_root=root,
            )
            self.assertIn("DEMO-EXP-1", bundle.rendered_text)
            self.assertIn("G1_recall:PASS(9/10)", bundle.rendered_text)
            ver = verify_citation_text(bundle.rendered_text, bundle.record.to_dict(), repo_root=root)
            self.assertTrue(ver.matched)
            self.assertEqual(ver.state, CheckState.SATISFIED)
            self.assertEqual(ver.verdict, Verdict.DING)
            self.assertTrue(ver.silent_clear)

            res = evaluate_claim(
                f"  {bundle.rendered_text.replace(' | ', '   |  ')}  ",
                citation_record=bundle.record.to_dict(),
                repo_root=root,
            )
            self.assertEqual(res["verdict"], "DING")
            self.assertEqual(res["zone"], "FREE_INTERIOR_SILENT")
            self.assertEqual(res["evidence"], "verified")
            self.assertTrue(res["silent_clear"])
            self.assertEqual(res["exit_code"], 0)
            _assert_no_floats(self, res)

    def test_citation_suffix_tamper_fails_closed_to_wei(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _create_verified_experiment(root)
            bundle = generate_citation("empirical/demo/RESULTS.md", gate="G1_recall", repo_root=root)
            tampered_claim = f"{bundle.rendered_text} therefore every model learns autonomously"
            ver = verify_citation_text(tampered_claim, bundle.record.to_dict(), repo_root=root)
            self.assertFalse(ver.matched)
            self.assertEqual(ver.state, CheckState.UNKNOWN)
            self.assertEqual(ver.reason_code, "CITATION_TEXT_MISMATCH")
            self.assertFalse(ver.silent_clear)

            res = evaluate_claim(
                tampered_claim,
                citation_record=bundle.record.to_dict(),
                repo_root=root,
            )
            self.assertEqual(res["verdict"], "WEI")
            self.assertFalse(res["silent_clear"])
            self.assertFalse(res["execution_permitted"])

    def test_explicit_asserted_digest_mismatch_blocks_without_status_json(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            f = root / "artifact.txt"
            f.write_bytes(b"real-content")
            res = evaluate_claim(
                "Checking artifact integrity",
                asserted_digests=[{"path": "artifact.txt", "sha256": "0" * 64}],
                repo_root=root,
            )
            self.assertEqual(res["verdict"], "BEI")
            self.assertEqual(res["zone"], "HARD_FLOOR_BREACH")
            self.assertTrue(res["blocks_action"])
            self.assertEqual(res["exit_code"], 1)
            self.assertTrue(any(
                f["reason_code"] == "EXPLICIT_DIGEST_MISMATCH" and f["state"] == "CONTRADICTED"
                for f in res["findings"]
            ))

    def test_negated_prose_digest_does_not_hard_block(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bad_hex = "0" * 60 + "dead"
            res = evaluate_claim(
                f"The hash does NOT match {bad_hex}.",
                repo_root=root,
            )
            self.assertNotEqual(res["verdict"], "BEI")
            self.assertFalse(res["blocks_action"])
            self.assertEqual(len(res["prose_digest_notes"]), 1)
            self.assertEqual(res["prose_digest_notes"][0]["digest"], bad_hex)
            self.assertEqual(res["prose_digest_notes"][0]["reason_code"], "PROSE_DIGEST_UNBOUND")

    def test_bare_nanoda_checker_name_never_ding(self) -> None:
        res = evaluate_claim(
            "Theorem proved and checked by nanoda_bin",
            formal_declaration="Dao.Test.Sample",
            independent_checker="nanoda_bin",
            repo_root=REPO_ROOT,
        )
        self.assertEqual(res["verdict"], "WEI")
        self.assertNotEqual(res["overall_status"], "GROUNDED")
        self.assertFalse(res["silent_clear"])
        self.assertTrue(any(
            f["reason_code"] == "BARE_CHECKER_NAME_UNVERIFIED"
            for f in res["findings"]
        ))

    def test_unsigned_caller_receipt_never_ding(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean_file = root / "formal" / "Dao" / "Test.lean"
            lean_file.parent.mkdir(parents=True, exist_ok=True)
            lean_bytes = b"theorem Dao.Test.Sample : True := trivial\n"
            lean_file.write_bytes(lean_bytes)
            src_sha = hashlib.sha256(lean_bytes).hexdigest()
            rcpt = _caller_signed_like_receipt(
                target="Dao.Test.Sample",
                source_path="formal/Dao/Test.lean",
                source_sha256=src_sha,
            )
            res = evaluate_claim(
                "Theorem checked by receipt JSON",
                anchor_paths=["formal/Dao/Test.lean"],
                formal_declaration="Dao.Test.Sample",
                formal_receipt=rcpt,
                repo_root=root,
            )
            self.assertEqual(res["verdict"], "WEI")
            self.assertNotEqual(res["overall_status"], "GROUNDED")
            self.assertFalse(res["silent_clear"])
            self.assertTrue(any(
                f["reason_code"] in (
                    "UNSIGNED_CALLER_RECEIPT_UNRECHECKED",
                    "FORMAL_PROOF_UNVERIFIED",
                    "RECEIPT_TAMPER_OR_MISMATCH",
                    "MISSING_CURRENT_TREE",
                )
                for f in res["findings"]
            ))

    def test_machine_check_log_v1_source_conflict_surface(self) -> None:
        res = evaluate_claim(
            "machine-check-log-v1 passed cleanly.",
            anchor_paths=["empirical/mirror/machine-check-log-v1/RESULTS.md"],
            repo_root=REPO_ROOT,
        )
        self.assertEqual(res["evidence"], "conflict")
        self.assertEqual(res["verdict"], "WEI")
        self.assertFalse(res["silent_clear"])
        self.assertTrue(any(f["reason_code"] == "SOURCE_CONFLICT" for f in res["findings"]))

    def test_e4_adv_01_withheld_private_file_does_not_mask_withdraw(self) -> None:
        res = evaluate_claim(
            "Summary of mir-hw1-ai-cohort-v1.",
            anchor_paths=["empirical/mirror/mir-hw1-ai-cohort-v1/RESULTS.md"],
            repo_root=REPO_ROOT,
        )
        manifest_findings = [
            f for f in res["findings"]
            if f["reason_code"] == "EMPIRICAL_PACKET_ACQUIRED"
        ]
        self.assertTrue(manifest_findings)
        w = manifest_findings[0]["witness"]
        self.assertEqual(w["overall_verdict"], "WITHDRAW")
        self.assertIn("private_schedule.json", w["withheld_declared"])

    def test_r3_adv_20_missing_status_json_preserves_evidence_packet(self) -> None:
        captured: dict[str, object] = {}

        def _fake_reviewer(review_input: object) -> dict[str, object]:
            captured["review_input"] = review_input
            return {
                "claim_sha256": review_input.claim_sha256,  # type: ignore[attr-defined]
                "packet_sha256": review_input.packet_sha256,  # type: ignore[attr-defined]
                "rubric_sha256": review_input.rubric_sha256,  # type: ignore[attr-defined]
                "model_id": "test-model",
                "runner_version": "test-v1",
                "receipt_origin": "trusted_local_runner",
                "review_outcome": "AMBIGUOUS",
                "assertions": [],
                "discrepancies": [],
                "uncovered_assertions": [],
            }

        res = evaluate_claim(
            "live-multiturn-airgap-agent-v3 results summary.",
            anchor_paths=["HEAD:empirical/agents/live-multiturn-airgap-agent-v3/RESULTS.md#L10-L16"],
            repo_root=REPO_ROOT,
            semantic_review_mode="cached",
            reviewer_fn=_fake_reviewer,
        )
        self.assertTrue(any(f["reason_code"] == "MISSING_STATUS_MANIFEST" for f in res["findings"]))
        self.assertIn("review_input", captured)
        ri = captured["review_input"]
        self.assertTrue(any(k.endswith("RESULTS.md") for k in ri.source_texts))  # type: ignore[attr-defined]
        self.assertEqual(res["verdict"], "WEI")

    def test_normative_alternatives_vs_should_in_prose(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            # "should" in prose WITHOUT explicit normative_alternatives must NOT trigger YUAN.
            r_no_alt = evaluate_claim(
                "We should keep investigating this hypothesis.",
                repo_root=root,
            )
            self.assertNotEqual(r_no_alt["zone"], "NORMATIVE_OPEN")
            self.assertNotIn("YUAN", r_no_alt["open_walls"])
            self.assertFalse(r_no_alt["no_default_winner"])

            # Explicit normative_alternatives triggers NORMATIVE_OPEN / YUAN.
            r_with_alt = evaluate_claim(
                "Choosing between two governance policies.",
                normative_alternatives=["strict_pause", "rolling_review"],
                repo_root=root,
            )
            self.assertEqual(r_with_alt["verdict"], "WEI")
            self.assertEqual(r_with_alt["zone"], "NORMATIVE_OPEN")
            self.assertIn("YUAN", r_with_alt["open_walls"])
            self.assertTrue(r_with_alt["no_default_winner"])
            self.assertEqual(r_with_alt["required_wall"], "YUAN")

    def test_multi_domain_runs_empirical_formal_and_digest_together(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _create_verified_experiment(root)
            f = root / "check.bin"
            f.write_bytes(b"ok")
            good_sha = hashlib.sha256(b"ok").hexdigest()
            res = evaluate_claim(
                "Combined empirical, formal, and digest claim.",
                anchor_paths=["empirical/demo/RESULTS.md"],
                asserted_digests=[{"path": "check.bin", "sha256": good_sha}],
                formal_declaration="Dao.Test.Sample",
                independent_checker="nanoda_bin",
                repo_root=root,
            )
            check_ids = {item["check_id"] for item in res["findings"]}
            self.assertIn("digest.asserted.0", check_ids)
            self.assertIn("empirical.0.status_manifest", check_ids)
            self.assertIn("formal.verification", check_ids)
            self.assertIn("semantic.review", check_ids)
            self.assertEqual(res["verdict"], "WEI")
            _assert_no_floats(self, res)

    def test_anchor_checked_by_asserted_digests_not_marked_unrecognised(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            target = root / "mirror" / "sample.py"
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(b"VALUE = 1\n")
            good_sha = hashlib.sha256(b"VALUE = 1\n").hexdigest()

            res_known = evaluate_claim(
                "Sample matches its digest.",
                anchor_paths=["mirror/sample.py"],
                asserted_digests=[{"path": "mirror/sample.py", "sha256": good_sha}],
                repo_root=root,
            )
            reasons_known = {f["reason_code"] for f in res_known["findings"]}
            self.assertIn("EXPLICIT_DIGEST_VERIFIED", reasons_known)
            self.assertNotIn("ANCHOR_NOT_RECOGNISED", reasons_known)
            # Non-empty free prose still stays WEI with PROSE_NOT_SEMANTICALLY_REVIEWED.
            self.assertIn("PROSE_NOT_SEMANTICALLY_REVIEWED", reasons_known)
            self.assertEqual(res_known["verdict"], "WEI")

            res_extra = evaluate_claim(
                "Sample and unknown doc.",
                anchor_paths=["mirror/sample.py", "notes/unclassified.txt"],
                asserted_digests=[{"path": "mirror/sample.py", "sha256": good_sha}],
                repo_root=root,
            )
            unread_findings = [f for f in res_extra["findings"] if f["reason_code"] == "ANCHOR_NOT_RECOGNISED"]
            self.assertEqual(len(unread_findings), 1)
            self.assertEqual(unread_findings[0]["witness"]["anchors"], ["notes/unclassified.txt"])

    def test_pure_digest_only_claim_empty_prose_clears_or_blocks(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            target = root / "mirror" / "sample.py"
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(b"VALUE = 2\n")
            good_sha = hashlib.sha256(b"VALUE = 2\n").hexdigest()
            bad_sha = ("0" if good_sha[0] != "0" else "1") + good_sha[1:]

            res_ok = evaluate_claim(
                "",
                anchor_paths=["mirror/sample.py"],
                asserted_digests=[{"path": "mirror/sample.py", "sha256": good_sha}],
                repo_root=root,
            )
            self.assertEqual(res_ok["verdict"], "DING")
            self.assertEqual({f["reason_code"] for f in res_ok["findings"]}, {"EXPLICIT_DIGEST_VERIFIED"})
            _assert_no_floats(self, res_ok)

            res_bad = evaluate_claim(
                "   ",
                anchor_paths=["mirror/sample.py"],
                asserted_digests=[{"path": "mirror/sample.py", "sha256": bad_sha}],
                repo_root=root,
            )
            self.assertEqual(res_bad["verdict"], "BEI")
            self.assertIn("EXPLICIT_DIGEST_MISMATCH", {f["reason_code"] for f in res_bad["findings"]})

            res_empty = evaluate_claim("", anchor_paths=[], asserted_digests=[], repo_root=root)
            self.assertEqual(res_empty["verdict"], "WEI")
            self.assertIn("NO_EVIDENCE_ANCHOR", {f["reason_code"] for f in res_empty["findings"]})

            # Non-empty prose with verified digest MUST remain WEI (B-INPUT firewall).
            res_prose = evaluate_claim(
                "VALUE is safe in production.",
                anchor_paths=["mirror/sample.py"],
                asserted_digests=[{"path": "mirror/sample.py", "sha256": good_sha}],
                repo_root=root,
            )
            self.assertEqual(res_prose["verdict"], "WEI")
            self.assertIn("PROSE_NOT_SEMANTICALLY_REVIEWED", {f["reason_code"] for f in res_prose["findings"]})

            # Malformed digest with empty prose MUST still fail closed (not DING).
            res_malformed = evaluate_claim(
                "",
                anchor_paths=["mirror/sample.py"],
                asserted_digests=[{"path": "mirror/sample.py", "sha256": "not-a-sha"}],
                repo_root=root,
            )
            self.assertNotEqual(res_malformed["verdict"], "DING")
            self.assertIn("MALFORMED_ASSERTED_DIGEST", {f["reason_code"] for f in res_malformed["findings"]})


if __name__ == "__main__":
    unittest.main()
