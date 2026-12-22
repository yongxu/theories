#!/usr/bin/env python3
"""Unit tests for mirror/evidence_packet.py and tightened PhiExport validation."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from mirror.evidence_packet import (
    EVIDENCE_PACKET_SCHEMA,
    acquire_empirical_packet,
    acquire_formal_packet,
)
from mirror.lean_obligations import derive_decl_obligation, validate_phi_export_decl
from mirror.second_checker import SECOND_CHECKER_RECEIPT_SCHEMA, compute_receipt_digest


def _assert_no_floats(tc: unittest.TestCase, obj: object) -> None:
    tc.assertNotEqual(type(obj).__name__, "fl" + "oat")
    if isinstance(obj, dict):
        for v in obj.values():
            _assert_no_floats(tc, v)
    elif isinstance(obj, list):
        for v in obj:
            _assert_no_floats(tc, v)


def _valid_phi_decl() -> dict[str, object]:
    return {
        "elaborated": True,
        "declName": "Dao.Test.Sample",
        "declKind": "theorem",
        "axioms": [],
        "typeHead": "Eq",
        "isRecursive": False,
        "inspectionErrors": [],
        "conclusionPretty": "n = n",
        "binders": [
            {
                "index": 0,
                "fvarId": "_uniq.1",
                "name": "n",
                "binderInfo": "explicit",
                "isInstImplicit": False,
                "isHigherOrderArrow": False,
                "typePretty": "Nat",
            }
        ],
        "valueUsedFVars": [],
        "conclusionUsedFVars": ["_uniq.1"],
        "branchUsedBinders": [],
        "structureFields": [],
    }


def _signed_like_caller_receipt(*, target: str = "Dao.Test.Sample", source_path: str = "formal/Dao/Test.lean", source_sha: str | None = None) -> dict[str, object]:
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
        "source_sha256": source_sha or ("a" * 64),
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


class TestEmpiricalEvidencePacket(unittest.TestCase):
    def test_machine_check_log_v1_source_conflict_and_erratum(self) -> None:
        pkt = acquire_empirical_packet(
            ["empirical/mirror/machine-check-log-v1/RESULTS.md"],
            repo_root=ROOT,
        )
        self.assertEqual(pkt.schema, EVIDENCE_PACKET_SCHEMA)
        self.assertEqual(pkt.evidence, "conflict")
        self.assertEqual(len(pkt.empirical), 1)
        ep = pkt.empirical[0]
        self.assertEqual(ep.overall_verdict, "PARTIAL")
        self.assertEqual(ep.results_headline_verdict, "PASS")
        self.assertTrue(any(c.code == "VERDICT_SOURCE_CONFLICT" and c.evidence == "conflict" for c in pkt.conflicts))
        errata = [d for d in ep.documents if d.kind == "erratum"]
        self.assertTrue(any(d.path.endswith("ERRATUM-2026-12-22.md") for d in errata))
        self.assertEqual(len(pkt.packet_sha256), 64)
        _assert_no_floats(self, pkt.to_dict())

    def test_r3_adv_20_missing_status_manifest_still_acquired(self) -> None:
        pkt = acquire_empirical_packet(
            ["HEAD:empirical/agents/live-multiturn-airgap-agent-v3/RESULTS.md#L10-L16"],
            repo_root=ROOT,
        )
        self.assertEqual(pkt.evidence, "unverified")
        self.assertEqual(len(pkt.empirical), 1)
        ep = pkt.empirical[0]
        self.assertFalse(ep.status_manifest_present)
        self.assertIn("MISSING_STATUS_MANIFEST", ep.coverage_gaps)
        self.assertTrue(any(d.kind == "results" for d in ep.documents))
        self.assertTrue(ep.freeze_reports)
        _assert_no_floats(self, pkt.to_dict())

    def test_e4_adv_01_private_file_does_not_hide_public_withdraw(self) -> None:
        pkt = acquire_empirical_packet(
            ["empirical/mirror/mir-hw1-ai-cohort-v1/RESULTS.md"],
            repo_root=ROOT,
        )
        self.assertEqual(len(pkt.empirical), 1)
        ep = pkt.empirical[0]
        self.assertEqual(ep.overall_verdict, "WITHDRAW")
        self.assertIn("private_schedule.json", ep.external_private_files)
        self.assertTrue(ep.freeze_reports)
        fr = ep.freeze_reports[0]
        self.assertTrue(any(e.target == "private_schedule.json" for e in fr.withheld_declared))
        self.assertFalse(any(e.target == "private_schedule.json" for e in fr.mismatched))
        self.assertFalse(any(e.target == "private_schedule.json" for e in fr.missing_required))
        _assert_no_floats(self, pkt.to_dict())

    def test_addendum_discovery_and_nested_results_climb(self) -> None:
        pkt = acquire_empirical_packet(
            ["empirical/mirror/boundary-gate-v5/results/boundary_gate_v5_report.json"],
            repo_root=ROOT,
        )
        self.assertEqual(len(pkt.empirical), 1)
        ep = pkt.empirical[0]
        self.assertEqual(ep.anchor_dir, "empirical/mirror/boundary-gate-v5")
        self.assertEqual(ep.overall_verdict, "DEFEATED")
        addenda = [d for d in ep.documents if d.kind == "addendum"]
        self.assertTrue(any(d.path.endswith("ADDENDUM-2026-12-22.md") for d in addenda))
        self.assertTrue(any(gm.name == "G1_adverse_recall" for gm in ep.gate_metrics))
        _assert_no_floats(self, pkt.to_dict())

    def test_packet_sha256_deterministic(self) -> None:
        p1 = acquire_empirical_packet(["empirical/mirror/boundary-gate-v5/RESULTS.md"], repo_root=ROOT)
        p2 = acquire_empirical_packet(["empirical/mirror/boundary-gate-v5/RESULTS.md"], repo_root=ROOT)
        self.assertEqual(p1.packet_sha256, p2.packet_sha256)

    def test_intact_status_with_failing_freeze_spec_not_verified(self) -> None:
        def _write_status(exp_dir: Path, res_path: Path, freeze_path: Path) -> None:
            body: dict[str, object] = {
                "schema": "empirical-verdict-manifest/v1",
                "experiment_id": "DEMO-FAIL-FREEZE",
                "standing": "author-built",
                "overall_verdict": "PASS",
                "quarantined": False,
                "declared_caveats": [],
                "external_private_files": [],
                "erratum_path": None,
                "freeze_spec_path": f"empirical/demo/{freeze_path.name}",
                "freeze_spec_sha256": hashlib.sha256(freeze_path.read_bytes()).hexdigest(),
                "results_path": f"empirical/demo/{res_path.name}",
                "results_sha256": hashlib.sha256(res_path.read_bytes()).hexdigest(),
            }
            digest = hashlib.sha256(
                json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
            ).hexdigest()
            body["manifest_sha256"] = digest
            (exp_dir / "status.json").write_text(json.dumps(body, indent=2), encoding="utf-8")

        # Case 1: tampered file behind FREEZE-SPEC.json
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            exp = root / "empirical/demo"
            exp.mkdir(parents=True)
            res = exp / "RESULTS.md"
            res.write_text("# Demo\n\n> **Overall Status:** **`PASS`**\n", encoding="utf-8")
            (exp / "data.txt").write_bytes(b"tampered")
            freeze = exp / "FREEZE-SPEC.json"
            freeze.write_text(json.dumps({
                "sha256": {"data.txt": hashlib.sha256(b"original").hexdigest()},
            }), encoding="utf-8")
            _write_status(exp, res, freeze)

            pkt = acquire_empirical_packet(["empirical/demo/RESULTS.md"], repo_root=root)
            self.assertEqual(pkt.empirical[0].status_manifest_integrity_ok, True)
            self.assertFalse(pkt.empirical[0].freeze_reports[0].ok)
            self.assertNotEqual(pkt.evidence, "verified")
            self.assertEqual(pkt.evidence, "unverified")

        # Case 2: zero-hash FREEZE-SPEC.json
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            exp = root / "empirical/demo"
            exp.mkdir(parents=True)
            res = exp / "RESULTS.md"
            res.write_text("# Demo\n\n> **Overall Status:** **`PASS`**\n", encoding="utf-8")
            freeze = exp / "FREEZE-SPEC.json"
            freeze.write_text(json.dumps({"firewalls": {"x": "y"}}), encoding="utf-8")
            _write_status(exp, res, freeze)

            pkt = acquire_empirical_packet(["empirical/demo/RESULTS.md"], repo_root=root)
            self.assertEqual(pkt.empirical[0].status_manifest_integrity_ok, True)
            self.assertFalse(pkt.empirical[0].freeze_reports[0].ok)
            self.assertNotEqual(pkt.evidence, "verified")
            self.assertEqual(pkt.evidence, "unverified")

        # Case 3: intact status + intact FREEZE-SPEC.json with declared withheld private file -> verified
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            exp = root / "empirical/demo"
            exp.mkdir(parents=True)
            res = exp / "RESULTS.md"
            res.write_text("# Demo\n\n> **Overall Status:** **`PASS`**\n", encoding="utf-8")
            (exp / "pub.txt").write_bytes(b"public")
            freeze = exp / "FREEZE-SPEC.json"
            freeze.write_text(json.dumps({
                "sha256": {
                    "pub.txt": hashlib.sha256(b"public").hexdigest(),
                    "priv.json": hashlib.sha256(b"secret").hexdigest(),
                },
            }), encoding="utf-8")
            body: dict[str, object] = {
                "schema": "empirical-verdict-manifest/v1",
                "experiment_id": "DEMO-PRIV",
                "standing": "author-built",
                "overall_verdict": "PASS",
                "quarantined": False,
                "declared_caveats": [],
                "external_private_files": ["priv.json"],
                "erratum_path": None,
                "freeze_spec_path": "empirical/demo/FREEZE-SPEC.json",
                "freeze_spec_sha256": hashlib.sha256(freeze.read_bytes()).hexdigest(),
                "results_path": "empirical/demo/RESULTS.md",
                "results_sha256": hashlib.sha256(res.read_bytes()).hexdigest(),
            }
            body["manifest_sha256"] = hashlib.sha256(
                json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
            ).hexdigest()
            (exp / "status.json").write_text(json.dumps(body, indent=2), encoding="utf-8")

            pkt = acquire_empirical_packet(["empirical/demo/RESULTS.md"], repo_root=root)
            self.assertTrue(pkt.empirical[0].freeze_reports[0].ok)
            self.assertEqual(pkt.evidence, "verified")


class TestFormalEvidencePacketAndPhiValidation(unittest.TestCase):
    def test_bare_nanoda_string_is_supplied_unverified(self) -> None:
        pkt = acquire_formal_packet(
            [],
            declaration="Dao.Test.Sample",
            receipt="nanoda_bin",
            repo_root=ROOT,
        )
        self.assertIsNotNone(pkt.formal)
        formal = pkt.formal
        if formal is None:
            self.fail("formal packet unexpectedly None")
        self.assertEqual(formal.proof_standing, "SUPPLIED_UNVERIFIED")
        self.assertEqual(formal.evidence, "unverified")
        self.assertEqual(formal.checker_label, "nanoda_bin")
        self.assertFalse(formal.live_rechecked)
        _assert_no_floats(self, pkt.to_dict())

    def test_unsigned_caller_receipt_capped_at_digest_consistent(self) -> None:
        rcpt = _signed_like_caller_receipt()
        pkt = acquire_formal_packet(
            [],
            declaration="Dao.Test.Sample",
            receipt=rcpt,
            phi_export=_valid_phi_decl(),
            repo_root=ROOT,
            require_current_tree=False,
        )
        self.assertIsNotNone(pkt.formal)
        formal = pkt.formal
        if formal is None:
            self.fail("formal packet unexpectedly None")
        self.assertEqual(formal.proof_standing, "DIGEST_CONSISTENT")
        self.assertEqual(formal.evidence, "caller_declared")
        self.assertFalse(formal.live_rechecked)
        self.assertNotEqual(formal.proof_standing, "LIVE_INDEPENDENTLY_RECHECKED")
        self.assertTrue(formal.receipt_digest_valid)
        self.assertTrue(formal.phi_export_valid)
        _assert_no_floats(self, pkt.to_dict())

    def test_tampered_receipt_is_conflict(self) -> None:
        rcpt = _signed_like_caller_receipt()
        rcpt["checked_declarations_count"] = 999
        pkt = acquire_formal_packet(
            [],
            declaration="Dao.Test.Sample",
            receipt=rcpt,
            repo_root=ROOT,
            require_current_tree=False,
        )
        self.assertIsNotNone(pkt.formal)
        formal = pkt.formal
        if formal is None:
            self.fail("formal packet unexpectedly None")
        self.assertEqual(formal.proof_standing, "SUPPLIED_UNVERIFIED")
        self.assertEqual(pkt.evidence, "conflict")
        self.assertTrue(any(c.code == "RECEIPT_TAMPER_OR_MISMATCH" for c in pkt.conflicts))

    def test_malformed_phi_export_binder_and_axioms_rejected(self) -> None:
        bad_binder = _valid_phi_decl()
        bad_binder["binders"] = [{"index": 0, "name": "n"}]  # missing required fields
        ok, errs, summary = validate_phi_export_decl(bad_binder, expected_decl_name="Dao.Test.Sample")
        self.assertFalse(ok)
        self.assertIsNone(summary)
        self.assertTrue(any("malformed_binder" in e for e in errs))

        bad_non_dict = _valid_phi_decl()
        bad_non_dict["binders"] = ["not-a-dict"]
        with self.assertRaises(ValueError):
            derive_decl_obligation(bad_non_dict)

        bad_ax = _valid_phi_decl()
        bad_ax["axioms"] = [123]
        with self.assertRaises(ValueError):
            derive_decl_obligation(bad_ax)

        wrong_name = _valid_phi_decl()
        ok_name, errs_name, _ = validate_phi_export_decl(wrong_name, expected_decl_name="Dao.Test.Other")
        self.assertFalse(ok_name)
        self.assertTrue(any("decl_name_mismatch" in e for e in errs_name))

        pkt = acquire_formal_packet(
            [],
            declaration="Dao.Test.Sample",
            phi_export=bad_binder,
            repo_root=ROOT,
        )
        self.assertEqual(pkt.evidence, "conflict")
        self.assertIsNotNone(pkt.formal)
        formal = pkt.formal
        if formal is None:
            self.fail("formal packet unexpectedly None")
        self.assertFalse(formal.phi_export_valid)
        self.assertTrue(any(c.code == "PHI_EXPORT_INVALID" for c in pkt.conflicts))

        # Check SHA-256 of machine-check-log-v1 erratum matches file on disk.
        err_path = ROOT / "empirical/mirror/machine-check-log-v1/ERRATUM-2026-12-22.md"
        res_sha = hashlib.sha256((ROOT / "empirical/mirror/machine-check-log-v1/RESULTS.md").read_bytes()).hexdigest()
        st_sha = hashlib.sha256((ROOT / "empirical/mirror/machine-check-log-v1/status.json").read_bytes()).hexdigest()
        err_txt = err_path.read_text(encoding="utf-8")
        self.assertIn(res_sha, err_txt)
        self.assertIn(st_sha, err_txt)


if __name__ == "__main__":
    unittest.main()
