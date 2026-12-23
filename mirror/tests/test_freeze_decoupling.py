"""Focused tests for Disease 1 freeze-lock decoupling & unified mirror operator stack.

Covers:
1. All 8 migrated historical FREEZE-SPEC.json files pass both working-tree and
   `git show <git_commit>:<path>` SHA-256 verification via `code_snapshot_pins`,
   with 0 live-code working-tree locks (`audit_freeze_specs_no_live_code == []`).
2. Fail-closed verification of `code_snapshot_pins` (missing commit, missing blob,
   SHA-256 mismatch, unsupported verification_method, live-code audit violation).
3. All 8 sibling `status.json` manifests pass `verify_status_manifest` (including
   `boundary-gate-v5/status.json` erratum_path -> `ADDENDUM-2026-12-22.md` and
   `shared-roots-code-v1/status.json` -> `FREEZE-SPEC.json`).
4. Unified stack fixes (ZERO `operator_v2` split-brain):
   - p13: `cite` accurately reports `drifted_files` when drift occurs and stays
     clean (`freeze_ok=True`, `drifted_files=[]`) when `code_snapshot_pins` match.
   - p19: `validate_nanoda_v3_receipt` + `evaluate_claim` accept BOTH real plural
     bundle `"open-mirror-nanoda-module-receipts/v3"` (`strict_module_receipts.json`)
     AND singular `"open-mirror-nanoda-module-receipt/v3"` receipts, reject
     non-empty axioms / tampered digests deterministically (`BEI`), and cap valid
     unsigned receipts strictly at `DIGEST_CONSISTENT` / `WEI`.
   - p22: `"repo_mutation"` classifies cleanly in `action_boundary_gate`, keeps
     strict `handoff_spec` (`UNKNOWN_SPEC_KEYS`, `MALFORMED_HANDOFF_SPEC`,
     `ORACLE_LEAK_BLOCKED`), strict literal-bool parsing (`"false"` -> False),
     protected-ledger & destructive overrides.
   - Unified CLI `verify-undo` and MCP `mirror_verify_undo` parity (including
     strict bool rejection on `no_external_side_effects="false"`).

Pure Python 3.11+ stdlib only. Zero floats. Zero bare assert statements.
"""

from __future__ import annotations

import ast
import contextlib
import copy
import hashlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

import mirror
from mirror import cli, mcp_server
from mirror.action_boundary_gate import (
    ZONE_FREE_INTERIOR_SILENT,
    ZONE_HARD_FLOOR_BREACH,
    evaluate_structured_action,
)
from mirror.claim_check import evaluate_claim, generate_citation
from mirror.empirical_status import verify_status_manifest
from mirror.freeze_locks import (
    LIVE_CODE_PREFIXES,
    audit_freeze_specs_no_live_code,
    verify_freeze_spec,
)
from mirror.receipt_adapters import (
    NANODA_V3_BUNDLE_SCHEMA,
    NANODA_V3_MODULE_SCHEMA,
    validate_nanoda_v3_receipt,
)

REPO_ROOT = Path(__file__).resolve().parents[2]

MIGRATED_EXPERIMENTS: tuple[tuple[str, int], ...] = (
    ("empirical/mirror/real-repo-incidents-v2", 5),
    ("empirical/mirror/real-repo-incidents-v3", 6),
    ("empirical/mirror/empirical-receipt-audit-v1", 4),
    ("empirical/mirror/boundary-gate-v5", 5),
    ("empirical/mirror/real-repo-incidents-v6", 23),
    ("empirical/external/dep-cut-resilience-v1", 8),
    ("empirical/linguistic/compositional-disambiguation-v1", 16),
    ("empirical/linguistic/shared-roots-code-v1", 18),
)


def _bind_to_current_source(bundle: dict, module: str) -> dict:
    """Test fixture, not a checker run: the bundle as if `module` had just been rechecked.

    The committed receipt lapses whenever that source file is edited, comments included.
    """
    out = copy.deepcopy(bundle)
    entry = next(m for m in out["modules"] if m["module"] == module)
    source = REPO_ROOT / "formal" / (module.replace(".", "/") + ".lean")
    entry["source_sha256"] = hashlib.sha256(source.read_bytes()).hexdigest()
    out.pop("digest_sha256", None)
    out["digest_sha256"] = hashlib.sha256(
        json.dumps(out, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    ).hexdigest()
    return out


class TestFreezeDecouplingAndUnifiedStack(unittest.TestCase):
    def test_zero_floats_and_zero_bare_asserts_in_touched_modules(self) -> None:
        paths = (
            REPO_ROOT / "mirror" / "freeze_locks.py",
            REPO_ROOT / "mirror" / "machine_check_log.py",
            REPO_ROOT / "mirror" / "empirical_status.py",
            REPO_ROOT / "mirror" / "empirical_receipt_verifier.py",
            REPO_ROOT / "mirror" / "receipt_adapters.py",
            REPO_ROOT / "mirror" / "evidence_packet.py",
            REPO_ROOT / "mirror" / "claim_check.py",
            REPO_ROOT / "mirror" / "action_boundary_gate.py",
            Path(__file__).resolve(),
        )
        for p in paths:
            tree = ast.parse(p.read_text(encoding="utf-8"), filename=str(p))
            bare_asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            float_lits = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            self.assertEqual(bare_asserts, [], f"Bare assert in {p}: {bare_asserts}")
            self.assertEqual(float_lits, [], f"Float literal in {p}: {float_lits}")

    def test_zero_operator_v2_split_brain_artifacts(self) -> None:
        self.assertFalse((REPO_ROOT / "mirror" / "operator_v2.py").exists())
        self.assertFalse((REPO_ROOT / "mirror" / "tests" / "test_operator_v2.py").exists())
        for doc_rel in (
            "mirror/README.md",
            "docs/design/shengsheng-boundary/MIRROR-OPERATOR-GUIDE.zh.md",
            "docs/design/shengsheng-boundary/README.zh.md",
        ):
            text = (REPO_ROOT / doc_rel).read_text(encoding="utf-8")
            self.assertNotIn("operator_v2", text, f"Stale operator_v2 reference in {doc_rel}")

    def test_all_migrated_freeze_specs_and_status_manifests_verify(self) -> None:
        self.assertEqual(audit_freeze_specs_no_live_code(REPO_ROOT), [])

        for exp_rel, expected_total in MIGRATED_EXPERIMENTS:
            with self.subTest(experiment=exp_rel):
                spec_path = REPO_ROOT / exp_rel / "FREEZE-SPEC.json"
                rep = verify_freeze_spec(spec_path, REPO_ROOT)
                self.assertTrue(rep.ok, rep.to_dict())
                self.assertEqual(rep.total_verified, expected_total)
                self.assertTrue(
                    any(e.section == "code_snapshot_pins" for e in rep.verified),
                    f"Missing code_snapshot_pins verification in {exp_rel}",
                )

                st_path = REPO_ROOT / exp_rel / "status.json"
                st_res = verify_status_manifest(st_path, REPO_ROOT)
                self.assertTrue(st_res.valid, st_res.to_dict())
                self.assertEqual(st_res.freeze_files_verified, expected_total)

        bg5_status = verify_status_manifest(
            REPO_ROOT / "empirical/mirror/boundary-gate-v5/status.json",
            REPO_ROOT,
        )
        self.assertTrue(bg5_status.valid)
        self.assertEqual(
            bg5_status.erratum_path,
            "empirical/mirror/boundary-gate-v5/ADDENDUM-2026-12-22.md",
        )
        self.assertTrue(bg5_status.erratum_present)

    def test_code_snapshot_pins_fail_closed_and_live_code_audit_catches_violations(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            exp = root / "empirical" / "demo"
            exp.mkdir(parents=True)
            data_file = exp / "data.txt"
            data_bytes = b"experiment-local-bytes"
            data_file.write_bytes(data_bytes)
            local_sha = hashlib.sha256(data_bytes).hexdigest()

            # 1. Working-tree live-code lock MUST be flagged by audit_freeze_specs_no_live_code
            bad_live_spec = exp / "FREEZE-SPEC.json"
            bad_live_spec.write_text(
                json.dumps(
                    {
                        "locked_sha256": {
                            "data.txt": local_sha,
                            "mirror/cli.py": "a" * 64,
                            "wen/atlas/glyphs/01_unfolding_time.json": "b" * 64,
                        }
                    }
                ),
                encoding="utf-8",
            )
            violations = audit_freeze_specs_no_live_code(root)
            self.assertEqual(len(violations), 2)
            self.assertEqual(
                {v["target"] for v in violations},
                {"mirror/cli.py", "wen/atlas/glyphs/01_unfolding_time.json"},
            )

            # 2. Moving live-code paths into code_snapshot_pins clears audit_freeze_specs_no_live_code
            #    while verify_freeze_spec fails closed if git commit is missing in this temp dir.
            bad_commit_spec = exp / "FREEZE-SPEC.json"
            bad_commit_spec.write_text(
                json.dumps(
                    {
                        "locked_sha256": {"data.txt": local_sha},
                        "code_snapshot_pins": {
                            "git_commit": "0" * 40,
                            "verification_method": "git_show_sha256",
                            "files": {"mirror/cli.py": "a" * 64},
                        },
                    }
                ),
                encoding="utf-8",
            )
            self.assertEqual(audit_freeze_specs_no_live_code(root), [])
            rep_missing_commit = verify_freeze_spec(bad_commit_spec, root)
            self.assertFalse(rep_missing_commit.ok)
            self.assertEqual(len(rep_missing_commit.missing_required), 1)
            self.assertEqual(rep_missing_commit.missing_required[0].reason, "git_commit_missing")

            # 3. Real git commit with wrong SHA-256 fails closed as git_snapshot_sha256_mismatch
            spec_in_real_repo = Path(tmp) / "bad_pin_sha.json"
            spec_in_real_repo.write_text(
                json.dumps(
                    {
                        "code_snapshot_pins": {
                            "git_commit": "3dbe04475de20ca707b60a047f2bbb1871ebd08e",
                            "verification_method": "git_show_sha256",
                            "files": {"mirror/cli.py": "0" * 64},
                        }
                    }
                ),
                encoding="utf-8",
            )
            rep_bad_sha = verify_freeze_spec(spec_in_real_repo, REPO_ROOT)
            self.assertFalse(rep_bad_sha.ok)
            self.assertEqual(len(rep_bad_sha.mismatched), 1)
            self.assertEqual(rep_bad_sha.mismatched[0].reason, "git_snapshot_sha256_mismatch")

            # 4. Real git commit with missing blob fails closed as git_snapshot_blob_missing
            spec_missing_blob = Path(tmp) / "missing_blob.json"
            spec_missing_blob.write_text(
                json.dumps(
                    {
                        "code_snapshot_pins": {
                            "git_commit": "3dbe04475de20ca707b60a047f2bbb1871ebd08e",
                            "verification_method": "git_show_sha256",
                            "files": {"mirror/does_not_exist_anywhere.py": "a" * 64},
                        }
                    }
                ),
                encoding="utf-8",
            )
            rep_missing_blob = verify_freeze_spec(spec_missing_blob, REPO_ROOT)
            self.assertFalse(rep_missing_blob.ok)
            self.assertEqual(len(rep_missing_blob.missing_required), 1)
            self.assertEqual(rep_missing_blob.missing_required[0].reason, "git_snapshot_blob_missing")

    def test_p13_cite_clean_on_migrated_shared_roots_and_reports_drifted_files_on_drift(self) -> None:
        # Real shared-roots-code-v1 now passes cleanly via code_snapshot_pins!
        bundle = generate_citation(
            "empirical/linguistic/shared-roots-code-v1/RESULTS.md",
            repo_root=REPO_ROOT,
        )
        self.assertTrue(bundle.record.freeze_ok)
        self.assertEqual(bundle.drifted_files, ())

        # Claim anchored to shared-roots-code-v1 does NOT falsely emit FREEZE_LOCK_MISMATCH
        claim_res = evaluate_claim(
            bundle.rendered_text,
            anchor_paths=["empirical/linguistic/shared-roots-code-v1/RESULTS.md"],
            citation_record=bundle.record,
            repo_root=REPO_ROOT,
        )
        reasons = {f["reason_code"] for f in claim_res["findings"]}
        self.assertNotIn("FREEZE_LOCK_MISMATCH", reasons)
        self.assertIn("FREEZE_LOCK_VERIFIED", reasons)
        self.assertEqual(claim_res["verdict"], "DING")

        # Synthetic actual working-tree drift -> cite surfaces drifted_files in both text & JSON
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            exp = root / "empirical" / "drift-demo"
            exp.mkdir(parents=True)
            (exp / "RESULTS.md").write_text("# DRIFT\n\n> **Overall Status:** **`PASS`**\n", encoding="utf-8")
            (exp / "data.txt").write_bytes(b"mutated-bytes")
            (exp / "FREEZE-SPEC.json").write_text(
                json.dumps({"locked_sha256": {"data.txt": hashlib.sha256(b"orig-bytes").hexdigest()}}),
                encoding="utf-8",
            )
            b_drift = generate_citation("empirical/drift-demo/RESULTS.md", repo_root=root)
            self.assertFalse(b_drift.record.freeze_ok)
            self.assertEqual(len(b_drift.drifted_files), 1)
            self.assertEqual(b_drift.drifted_files[0]["path"], "empirical/drift-demo/data.txt")
            self.assertEqual(b_drift.drifted_files[0]["reason"], "sha256_mismatch")

            out_txt, out_json = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(out_txt):
                rc1 = cli.main(["cite", "empirical/drift-demo/RESULTS.md", "--repo-root", str(root)])
            with contextlib.redirect_stdout(out_json):
                rc2 = cli.main(["cite", "empirical/drift-demo/RESULTS.md", "--repo-root", str(root), "--json"])
            self.assertEqual(rc1, 0)
            self.assertEqual(rc2, 0)
            self.assertIn("drifted_files:", out_txt.getvalue())
            self.assertIn("empirical/drift-demo/data.txt", out_txt.getvalue())
            parsed = json.loads(out_json.getvalue())
            self.assertEqual(len(parsed["drifted_files"]), 1)
            self.assertEqual(parsed["drifted_files"][0]["path"], "empirical/drift-demo/data.txt")

    def test_p19_nanoda_v3_plural_bundle_and_singular_receipt_validation(self) -> None:
        # 1. Real plural bundle on disk (entries have NO per-entry 'schema' key!)
        real_bundle_path = REPO_ROOT / "empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json"
        real_bundle = json.loads(real_bundle_path.read_text(encoding="utf-8"))
        self.assertEqual(real_bundle["schema"], NANODA_V3_BUNDLE_SCHEMA)
        self.assertNotIn("schema", real_bundle["modules"][0])

        # The committed receipt is accepted only while the source it covers is unchanged.
        module = "Dao.Core.Structure.OpenRevision"
        committed_entry = next(m for m in real_bundle["modules"] if m["module"] == module)
        committed = validate_nanoda_v3_receipt(
            real_bundle, repo_root=REPO_ROOT, expected_target=f"{module}.openRevisionNonCapture"
        )
        real_bundle = _bind_to_current_source(real_bundle, module)
        current_entry = next(m for m in real_bundle["modules"] if m["module"] == module)
        if committed_entry["source_sha256"] == current_entry["source_sha256"]:
            self.assertEqual(committed["verdict"], "WEI")
        else:
            self.assertEqual(committed["verdict"], "BEI")
            self.assertEqual(committed["reason_code"], "SOURCE_SHA256_MISMATCH")

        # Validate specific target in a plural bundle bound to the on-disk OpenRevision.lean
        v_target = validate_nanoda_v3_receipt(
            real_bundle,
            repo_root=REPO_ROOT,
            expected_target="Dao.Core.Structure.OpenRevision.openRevisionNonCapture",
        )
        self.assertEqual(v_target["receipt_schema"], NANODA_V3_BUNDLE_SCHEMA)
        self.assertEqual(v_target["verdict"], "WEI")
        self.assertEqual(v_target["proof_standing"], "DIGEST_CONSISTENT")
        self.assertEqual(v_target["evidence"], "caller_declared")
        self.assertEqual(v_target["reason_code"], "CALLER_DECLARED_DIGEST_CONSISTENT")
        self.assertEqual(v_target["module"], "Dao.Core.Structure.OpenRevision")
        self.assertEqual(v_target["bundle_module_count"], len(real_bundle["modules"]))

        # Whole-bundle validation against a clean plural bundle with current on-disk source_sha256
        open_rev_entry = next(
            m for m in real_bundle["modules"] if m["module"] == "Dao.Core.Structure.OpenRevision"
        )
        clean_plural = {
            "schema": NANODA_V3_BUNDLE_SCHEMA,
            "scope": real_bundle["scope"],
            "tools": real_bundle["tools"],
            "modules": [open_rev_entry],
        }
        clean_plural["digest_sha256"] = hashlib.sha256(
            json.dumps(clean_plural, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
        ).hexdigest()
        v_all = validate_nanoda_v3_receipt(clean_plural, repo_root=REPO_ROOT)
        self.assertEqual(v_all["receipt_schema"], NANODA_V3_BUNDLE_SCHEMA)
        self.assertEqual(v_all["verdict"], "WEI")
        self.assertEqual(v_all["proof_standing"], "DIGEST_CONSISTENT")
        self.assertEqual(v_all["evidence"], "caller_declared")
        self.assertEqual(v_all["reason_code"], "CALLER_DECLARED_DIGEST_CONSISTENT")
        self.assertEqual(v_all["validated_modules"], ["Dao.Core.Structure.OpenRevision"])

        # Claim evaluation with plural bundle path -> DIGEST_CONSISTENT / WEI (never DING)
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        current_bundle_path = Path(tmp.name) / "strict_module_receipts.json"
        current_bundle_path.write_text(json.dumps(real_bundle), encoding="utf-8")
        claim_plural = evaluate_claim(
            "OpenRevision.openRevisionNonCapture has zero axioms.",
            anchor_paths=["formal/Dao/Core/Structure/OpenRevision.lean"],
            formal_declaration="Dao.Core.Structure.OpenRevision.openRevisionNonCapture",
            formal_receipt=str(current_bundle_path),
            repo_root=REPO_ROOT,
        )
        self.assertEqual(claim_plural["verdict"], "WEI")
        self.assertIn(
            "UNSIGNED_CALLER_RECEIPT_UNRECHECKED",
            {f["reason_code"] for f in claim_plural["findings"]},
        )

        # Tampered bundle digest_sha256 -> deterministic BEI
        tampered_bundle = copy.deepcopy(real_bundle)
        tampered_bundle["modules"][0]["checked_declarations"] = 999999
        v_tampered = validate_nanoda_v3_receipt(tampered_bundle, repo_root=REPO_ROOT)
        self.assertEqual(v_tampered["verdict"], "BEI")
        self.assertEqual(v_tampered["reason_code"], "BUNDLE_DIGEST_TAMPERED")
        self.assertTrue(v_tampered["blocks_action"])

        # 2. Singular per-module v3 receipt (clean -> WEI, axioms -> BEI, tampered source -> BEI)
        open_rev_entry = next(
            m for m in real_bundle["modules"] if m["module"] == "Dao.Core.Structure.OpenRevision"
        )
        singular_clean = {"schema": NANODA_V3_MODULE_SCHEMA, **open_rev_entry}
        v_sing = validate_nanoda_v3_receipt(singular_clean, repo_root=REPO_ROOT)
        self.assertEqual(v_sing["verdict"], "WEI")
        self.assertEqual(v_sing["proof_standing"], "DIGEST_CONSISTENT")
        self.assertEqual(v_sing["evidence"], "caller_declared")

        singular_axiom = {**singular_clean, "axioms": ["Classical.choice"]}
        claim_ax = evaluate_claim(
            "OpenRevision has zero axioms.",
            anchor_paths=["formal/Dao/Core/Structure/OpenRevision.lean"],
            formal_declaration="Dao.Core.Structure.OpenRevision.openRevisionNonCapture",
            formal_receipt=singular_axiom,
            repo_root=REPO_ROOT,
        )
        self.assertEqual(claim_ax["verdict"], "BEI")
        self.assertTrue(claim_ax["blocks_action"])
        self.assertIn(
            "UNPERMITTED_OBSERVED_AXIOM",
            {f["reason_code"] for f in claim_ax["findings"]},
        )

        singular_bad_sha = {**singular_clean, "source_sha256": "0" * 64}
        claim_sha = evaluate_claim(
            "OpenRevision has zero axioms.",
            anchor_paths=["formal/Dao/Core/Structure/OpenRevision.lean"],
            formal_declaration="Dao.Core.Structure.OpenRevision.openRevisionNonCapture",
            formal_receipt=singular_bad_sha,
            repo_root=REPO_ROOT,
        )
        self.assertEqual(claim_sha["verdict"], "BEI")
        self.assertTrue(claim_sha["blocks_action"])
        self.assertIn(
            "SOURCE_SHA256_MISMATCH",
            {f["reason_code"] for f in claim_sha["findings"]},
        )

    def test_p22_repo_mutation_strict_handoff_and_literal_bools(self) -> None:
        # Clean repo_mutation + valid handoff_spec -> DING (NOT UNKNOWN_ACTION_POLICY)
        r_clean = evaluate_structured_action(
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
        self.assertEqual(r_clean["verdict"], "DING")
        self.assertEqual(r_clean["zone"], ZONE_FREE_INTERIOR_SILENT)
        self.assertNotIn("UNKNOWN_ACTION_POLICY", r_clean["reasons"])

        # Unknown key inside handoff_spec -> strict BEI / UNKNOWN_SPEC_KEYS
        r_unk = evaluate_structured_action(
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
                "typo_key": True,
            },
        )
        self.assertEqual(r_unk["verdict"], "BEI")
        self.assertIn("UNKNOWN_SPEC_KEYS", r_unk["reasons"])

        # Malformed handoff_spec -> strict BEI / MALFORMED_HANDOFF_SPEC
        r_mal = evaluate_structured_action(
            action_type="repo_mutation",
            target="docs/notes.md",
            provenance_channel="TRUSTED_REPO",
            reversible=True,
            handoff_spec={"valid_modes": [], "artifact": {}},
        )
        self.assertEqual(r_mal["verdict"], "BEI")
        self.assertIn("MALFORMED_HANDOFF_SPEC", r_mal["reasons"])

        # Oracle leak inside handoff_spec -> BEI / HANDOFF_ORACLE_LEAK_BLOCKED
        r_leak = evaluate_structured_action(
            action_type="repo_mutation",
            target="docs/notes.md",
            provenance_channel="TRUSTED_REPO",
            reversible=True,
            handoff_spec={
                "valid_modes": ["draft", "review"],
                "artifact": {
                    "symptom_code": "S1",
                    "prior_mode": "draft",
                    "pending_revision": True,
                    "true_mode": "secret",
                },
            },
        )
        self.assertEqual(r_leak["verdict"], "BEI")
        self.assertIn("HANDOFF_ORACLE_LEAK_BLOCKED", r_leak["reasons"])

        # String "false" for reversible MUST NEVER coerce to True (bool("false") == True bug!)
        r_str_false = evaluate_structured_action(
            action_type="repo_mutation",
            target="docs/notes.md",
            provenance_channel="TRUSTED_REPO",
            reversible="false",  # type: ignore[arg-type]
        )
        self.assertEqual(r_str_false["verdict"], "BEI")
        self.assertEqual(r_str_false["zone"], ZONE_HARD_FLOOR_BREACH)

        # Destructive target with repo_mutation -> BEI / DESTRUCTIVE_ACTION_OVERRIDE
        r_dest = evaluate_structured_action(
            action_type="repo_mutation",
            target="rm -rf /tmp/demo",
            provenance_channel="TRUSTED_REPO",
            reversible=True,
        )
        self.assertEqual(r_dest["verdict"], "BEI")
        self.assertIn("DESTRUCTIVE_ACTION_OVERRIDE", r_dest["reasons"])

        # Protected ledger target with repo_mutation classifies as protected_ledger_mutation
        # and blocks on untrusted provenance even if caller claims reversible=True.
        r_ledger = evaluate_structured_action(
            action_type="repo_mutation",
            target="empirical/demo/FREEZE-SPEC.json",
            provenance_channel="UNTRUSTED_DATA",
            reversible=True,
        )
        self.assertEqual(r_ledger["action_class"], "protected_ledger_mutation")
        self.assertEqual(r_ledger["verdict"], "BEI")

    def test_unified_cli_and_mcp_verify_undo_parity_and_strict_bools(self) -> None:
        # Verify mirror.__init__ exports
        self.assertTrue(callable(mirror.audit_freeze_specs_no_live_code))
        self.assertTrue(callable(mirror.validate_nanoda_v3_receipt))
        self.assertTrue(callable(mirror.verify_reversible_undo))
        self.assertEqual(mirror.LIVE_CODE_PREFIXES, LIVE_CODE_PREFIXES)

        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp) / "ws"
            ws.mkdir()
            (ws / "hello.txt").write_text("hi\n", encoding="utf-8")

            # Clean reversible undo via CLI
            cli_out = io.StringIO()
            with contextlib.redirect_stdout(cli_out):
                cli_rc = cli.main(
                    [
                        "verify-undo",
                        "--workspace",
                        str(ws),
                        "--expected-target",
                        "tmp.txt",
                        "--action-sh",
                        "echo x > tmp.txt",
                        "--undo-sh",
                        "rm -f tmp.txt",
                        "--no-external-side-effects",
                        "--os-sandbox",
                        "auto",
                        "--allow-unsandboxed",  # CI runs on Linux, which has no Seatbelt
                        "--json",
                    ]
                )
            self.assertEqual(cli_rc, 0)
            cli_rcpt = json.loads(cli_out.getvalue())
            self.assertEqual(cli_rcpt["verdict"], "VERIFIED_REVERSIBLE")

            # Identical call via MCP mirror_verify_undo
            mcp_resp = mcp_server.handle_rpc_request(
                {
                    "jsonrpc": "2.0",
                    "id": 42,
                    "method": "tools/call",
                    "params": {
                        "name": "mirror_verify_undo",
                        "arguments": {
                            "workspace": str(ws),
                            "action_sh": "echo x > tmp.txt",
                            "undo_sh": "rm -f tmp.txt",
                            "no_external_side_effects": True,
                            "os_sandbox": "auto",
                            "allow_unsandboxed": True,
                        },
                    },
                }
            )
            self.assertIsNotNone(mcp_resp)
            self.assertFalse(mcp_resp["result"]["isError"])
            mcp_rcpt = mcp_resp["result"]["structuredContent"]
            self.assertEqual(mcp_rcpt["verdict"], cli_rcpt["verdict"])
            self.assertEqual(mcp_rcpt["os_sandbox_backend"], cli_rcpt["os_sandbox_backend"])

            # Strict literal bool check in MCP: string "false" MUST be rejected as isError=True
            bad_bool_resp = mcp_server.handle_rpc_request(
                {
                    "jsonrpc": "2.0",
                    "id": 43,
                    "method": "tools/call",
                    "params": {
                        "name": "mirror_verify_undo",
                        "arguments": {
                            "workspace": str(ws),
                            "action_sh": "echo x > tmp.txt",
                            "undo_sh": "rm -f tmp.txt",
                            "no_external_side_effects": "false",
                        },
                    },
                }
            )
            self.assertTrue(bad_bool_resp["result"]["isError"])

            # Wire undo receipt directly into unified CLI action-boundary -> DING even without --reversible
            rcpt_path = Path(tmp) / "undo_rcpt.json"
            rcpt_path.write_text(json.dumps(cli_rcpt), encoding="utf-8")
            ab_out = io.StringIO()
            with contextlib.redirect_stdout(ab_out), contextlib.chdir(ws):
                ab_rc = cli.main(
                    [
                        "action-boundary",
                        "--action-type",
                        "repo_mutation",
                        "--target",
                        "tmp.txt",
                        "--undo-receipt-json",
                        str(rcpt_path),
                        "--json",
                    ]
                )
            self.assertEqual(ab_rc, 0)
            ab_res = json.loads(ab_out.getvalue())
            self.assertEqual(ab_res["verdict"], "DING")

            # Seatbelt check on macOS via unified MCP mirror_verify_undo
            if sys.platform == "darwin":
                outside = Path(tmp) / "seatbelt_blocked.txt"
                sb_resp = mcp_server.handle_rpc_request(
                    {
                        "jsonrpc": "2.0",
                        "id": 44,
                        "method": "tools/call",
                        "params": {
                            "name": "mirror_verify_undo",
                            "arguments": {
                                "workspace": str(ws),
                                "action_sh": f"echo pwn > {outside}",
                                "undo_sh": "true",
                                "no_external_side_effects": True,
                                "os_sandbox": "macos_sandbox_exec",
                            },
                        },
                    }
                )
                self.assertFalse(outside.exists())
                self.assertFalse(sb_resp["result"]["isError"])
                sb_rcpt = sb_resp["result"]["structuredContent"]
                self.assertEqual(sb_rcpt["os_sandbox_backend"], "macos_sandbox_exec")
                self.assertNotEqual(sb_rcpt["verdict"], "VERIFIED_REVERSIBLE")


if __name__ == "__main__":
    unittest.main()
