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
import importlib.util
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
    NANODA_V3_CONTRADICTED_REASON_CODES,
    NANODA_V3_MODULE_SCHEMA,
    _v3_compute_closure,
    validate_nanoda_v3_receipt,
)

REPO_ROOT = Path(__file__).resolve().parents[2]

# The receipt generator is the reference for source/closure binding: the fixture rebinds with it,
# so the validator's own closure hash is checked against an independent implementation.
_GEN_PATH = REPO_ROOT / "empirical" / "mirror" / "nanoda-receipts-v3" / "generate_receipts.py"
_GEN_SPEC = importlib.util.spec_from_file_location("nanoda_receipts_v3_fixture", _GEN_PATH)
_GEN = importlib.util.module_from_spec(_GEN_SPEC)
_GEN_SPEC.loader.exec_module(_GEN)

_REAL_BUNDLE_PATH = REPO_ROOT / "empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json"
_OPEN_REV = "Dao.Core.Structure.OpenRevision"
_BARREL = "Dao.Core"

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


def _bind_to_current_source(bundle: dict, module: str, *more: str) -> dict:
    """Test fixture, not a checker run: the bundle as if `module` (and `more`) had just been rechecked.

    The committed receipt lapses whenever that source file, any file it imports or the Lean/Lake
    setup is edited, comments included; `source_sha256`, `closure_modules` and `closure_sha256`
    are recomputed with the receipt generator's own `Tree.binding`, then the bundle digest.
    """
    out = copy.deepcopy(bundle)
    tree = _GEN.Tree(REPO_ROOT)
    for name in (module, *more):
        entry = next(m for m in out["modules"] if m["module"] == name)
        entry.update(tree.binding(name))
    out["digest_sha256"] = _bundle_digest(out)
    return out


def _bundle_digest(bundle: dict) -> str:
    out = {k: v for k, v in bundle.items() if k != "digest_sha256"}
    return hashlib.sha256(
        json.dumps(out, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    ).hexdigest()


class TestFreezeDecouplingAndUnifiedStack(unittest.TestCase):
    def test_zero_floats_and_zero_bare_asserts_in_touched_modules(self) -> None:
        paths = (
            REPO_ROOT / "mirror" / "verifiers" / "freeze_locks.py",
            REPO_ROOT / "mirror" / "verifiers" / "machine_check_log.py",
            REPO_ROOT / "mirror" / "verifiers" / "empirical_status.py",
            REPO_ROOT / "mirror" / "verifiers" / "empirical_receipt_verifier.py",
            *sorted((REPO_ROOT / "mirror" / "verifiers" / "receipt_adapters").glob("*.py")),
            REPO_ROOT / "mirror" / "verifiers" / "evidence_packet.py",
            REPO_ROOT / "mirror" / "verifiers" / "claim_check.py",
            *sorted((REPO_ROOT / "mirror" / "guards" / "action_boundary_gate").glob("*.py")),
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

        module = "Dao.Core.Structure.OpenRevision"
        committed_entry = next(m for m in real_bundle["modules"] if m["module"] == module)
        committed = validate_nanoda_v3_receipt(
            real_bundle, repo_root=REPO_ROOT, expected_target=f"{module}.openRevisionNonCapture"
        )
        real_bundle = _bind_to_current_source(real_bundle, module)
        current_entry = next(m for m in real_bundle["modules"] if m["module"] == module)
        # The committed receipt is accepted only while its whole binding (source, import closure
        # and Lean/Lake setup) is unchanged; a source change is reported before a closure change.
        if committed_entry["source_sha256"] != current_entry["source_sha256"]:
            self.assertEqual(committed["verdict"], "BEI")
            self.assertEqual(committed["reason_code"], "SOURCE_SHA256_MISMATCH")
        elif committed_entry["closure_sha256"] != current_entry["closure_sha256"]:
            self.assertEqual(committed["verdict"], "BEI")
            self.assertEqual(committed["reason_code"], "CLOSURE_SHA256_MISMATCH")
        elif committed_entry.get("closure_modules") != current_entry["closure_modules"]:
            self.assertEqual(committed["verdict"], "BEI")
            self.assertEqual(committed["reason_code"], "CLOSURE_MODULES_MISMATCH")
        else:
            self.assertEqual(committed["verdict"], "WEI", committed.get("detail"))
            self.assertEqual(committed["reason_code"], "CALLER_DECLARED_DIGEST_CONSISTENT")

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

    def _bound_entries(self) -> tuple[dict, dict, dict]:
        bundle = _bind_to_current_source(
            json.loads(_REAL_BUNDLE_PATH.read_text(encoding="utf-8")), _OPEN_REV, _BARREL
        )
        open_rev = copy.deepcopy(next(m for m in bundle["modules"] if m["module"] == _OPEN_REV))
        barrel = copy.deepcopy(next(m for m in bundle["modules"] if m["module"] == _BARREL))
        self.assertEqual(open_rev["status"], "VERIFIED")
        self.assertEqual(barrel["status"], "IMPORT_ONLY")
        return bundle, open_rev, barrel

    def _plural(self, bundle: dict, entries: list[dict]) -> dict:
        out = {
            "schema": NANODA_V3_BUNDLE_SCHEMA,
            "scope": bundle["scope"],
            "tools": bundle["tools"],
            "modules": entries,
        }
        out["digest_sha256"] = _bundle_digest(out)
        return out

    def _assert_fail_closed(self, res: dict, reason_code: str, *, tampered: bool | None = None) -> None:
        self.assertEqual(res["verdict"], "BEI", res.get("detail"))
        self.assertEqual(res["exit_code"], 1)
        self.assertTrue(res["blocks_action"])
        self.assertEqual(res["reason_code"], reason_code, res.get("detail"))
        if tampered is not None:
            self.assertIs(res["tampered"], tampered)

    def test_v3_closure_hash_matches_receipt_generator_bit_for_bit(self) -> None:
        tree = _GEN.Tree(REPO_ROOT)
        for module in (_OPEN_REV, _BARREL, "Dao.Core.Kernel"):
            with self.subTest(module=module):
                closure, digest = _v3_compute_closure(REPO_ROOT, module)
                ref = tree.binding(module)
                self.assertEqual(closure, tree.closure(module))
                self.assertEqual(len(closure), ref["closure_modules"])
                self.assertEqual(digest, ref["closure_sha256"])

    def test_v3_stale_closure_sha256_with_current_source_fails_closed(self) -> None:
        bundle, open_rev, barrel = self._bound_entries()
        for entry in (open_rev, barrel):
            with self.subTest(module=entry["module"]):
                stale = {"schema": NANODA_V3_MODULE_SCHEMA, **entry, "closure_sha256": "0" * 64}
                res = validate_nanoda_v3_receipt(stale, repo_root=REPO_ROOT)
                self._assert_fail_closed(res, "CLOSURE_SHA256_MISMATCH", tampered=True)
                self.assertEqual(res["reasons"], ["CLOSURE_SHA256_MISMATCH"])

        # Same in a plural bundle whose digest is re-signed over the stale closure.
        stale_entry = {**open_rev, "closure_sha256": "f" * 64}
        res_plural = validate_nanoda_v3_receipt(
            self._plural(bundle, [stale_entry]),
            repo_root=REPO_ROOT,
            expected_target=f"{_OPEN_REV}.openRevisionNonCapture",
        )
        self._assert_fail_closed(res_plural, "CLOSURE_SHA256_MISMATCH", tampered=True)

    def test_v3_closure_modules_mismatch_fails_closed(self) -> None:
        _bundle, open_rev, barrel = self._bound_entries()
        for entry in (open_rev, barrel):
            for bad in (entry["closure_modules"] + 1, str(entry["closure_modules"]), True):
                with self.subTest(module=entry["module"], bad=bad):
                    sing = {"schema": NANODA_V3_MODULE_SCHEMA, **entry, "closure_modules": bad}
                    res = validate_nanoda_v3_receipt(sing, repo_root=REPO_ROOT)
                    self._assert_fail_closed(res, "CLOSURE_MODULES_MISMATCH")

    def test_v3_spoofed_import_only_on_declaration_module_fails_closed(self) -> None:
        _bundle, open_rev, _barrel = self._bound_entries()
        spoof = {
            "schema": NANODA_V3_MODULE_SCHEMA,
            "module": _OPEN_REV,
            "source_sha256": open_rev["source_sha256"],
            "closure_sha256": open_rev["closure_sha256"],
            "closure_modules": open_rev["closure_modules"],
            "status": "import_only ",
        }
        res = validate_nanoda_v3_receipt(spoof, repo_root=REPO_ROOT, expected_target=_OPEN_REV)
        self._assert_fail_closed(res, "IMPORT_ONLY_NOT_BARREL", tampered=True)
        self.assertEqual(res["reasons"], ["IMPORT_ONLY_NOT_BARREL"])

    def test_v3_import_only_barrel_never_covers_children(self) -> None:
        bundle, open_rev, barrel = self._bound_entries()
        child = "Dao.Core.UnverifiedChild.thm"

        # Plural: Dao.Core (IMPORT_ONLY) must not launder a child target by prefix.
        plural = self._plural(bundle, [barrel])
        res_plural = validate_nanoda_v3_receipt(plural, repo_root=REPO_ROOT, expected_target=child)
        self.assertEqual(res_plural["reason_code"], "MODULE_NOT_IN_RECEIPT_BUNDLE")
        self.assertNotEqual(res_plural["verdict"], "DING")
        self.assertNotIn("CALLER_DECLARED_DIGEST_CONSISTENT", res_plural["reasons"])
        # Also with a real VERIFIED sibling present: the barrel still matches nothing below it.
        res_mixed = validate_nanoda_v3_receipt(
            self._plural(bundle, [barrel, open_rev]), repo_root=REPO_ROOT, expected_target=child
        )
        self.assertEqual(res_mixed["reason_code"], "MODULE_NOT_IN_RECEIPT_BUNDLE")
        # Exact match on the barrel itself is allowed.
        res_exact = validate_nanoda_v3_receipt(plural, repo_root=REPO_ROOT, expected_target=_BARREL)
        self.assertEqual(res_exact["verdict"], "WEI", res_exact.get("detail"))
        self.assertEqual(res_exact["reason_code"], "CALLER_DECLARED_DIGEST_CONSISTENT")
        self.assertEqual(res_exact["entry_status"], "IMPORT_ONLY")

        # Singular: same rule.
        sing = {"schema": NANODA_V3_MODULE_SCHEMA, **barrel}
        res_sing = validate_nanoda_v3_receipt(sing, repo_root=REPO_ROOT, expected_target=child)
        self._assert_fail_closed(res_sing, "TARGET_MODULE_MISMATCH")
        res_sing_exact = validate_nanoda_v3_receipt(sing, repo_root=REPO_ROOT, expected_target=_BARREL)
        self.assertEqual(res_sing_exact["verdict"], "WEI", res_sing_exact.get("detail"))
        self.assertEqual(res_sing_exact["exit_code"], 2)
        self.assertFalse(res_sing_exact["blocks_action"])
        self.assertEqual(res_sing_exact["proof_standing"], "DIGEST_CONSISTENT")
        self.assertEqual(res_sing_exact["evidence"], "caller_declared")
        self.assertEqual(
            res_sing_exact["reasons"],
            ["CALLER_DECLARED_DIGEST_CONSISTENT", "NOT_LIVE_INDEPENDENTLY_RECHECKED", "IMPORT_ONLY_BARREL"],
        )

        # A VERIFIED entry still covers its own declarations by prefix.
        res_verified = validate_nanoda_v3_receipt(
            {"schema": NANODA_V3_MODULE_SCHEMA, **open_rev},
            repo_root=REPO_ROOT,
            expected_target=f"{_OPEN_REV}.openRevisionNonCapture",
        )
        self.assertEqual(res_verified["verdict"], "WEI", res_verified.get("detail"))
        self.assertEqual(res_verified["reason_code"], "CALLER_DECLARED_DIGEST_CONSISTENT")

    def test_v3_plural_bundle_with_verified_and_import_only_entries(self) -> None:
        bundle, open_rev, barrel = self._bound_entries()
        res = validate_nanoda_v3_receipt(self._plural(bundle, [open_rev, barrel]), repo_root=REPO_ROOT)
        self.assertEqual(res["verdict"], "WEI", res.get("detail"))
        self.assertEqual(res["exit_code"], 2)
        self.assertFalse(res["blocks_action"])
        self.assertFalse(res["tampered"])
        self.assertEqual(res["proof_standing"], "DIGEST_CONSISTENT")
        self.assertEqual(res["evidence"], "caller_declared")
        self.assertEqual(res["reason_code"], "CALLER_DECLARED_DIGEST_CONSISTENT")
        self.assertIn("IMPORT_ONLY_BARREL", res["reasons"])
        self.assertEqual(res["validated_modules"], [_OPEN_REV])
        self.assertEqual(res["import_only_modules"], [_BARREL])
        self.assertEqual(res["bundle_module_count"], 2)

        # Optional fields on an IMPORT_ONLY entry are still validated when present.
        for key, bad in (("export_sha256", "XYZ"), ("checked_declarations", -1), ("axioms", [""])):
            with self.subTest(key=key):
                sing = {"schema": NANODA_V3_MODULE_SCHEMA, **barrel, key: bad}
                res_bad = validate_nanoda_v3_receipt(sing, repo_root=REPO_ROOT)
                self.assertNotEqual(res_bad["reason_code"], "CALLER_DECLARED_DIGEST_CONSISTENT")
        res_ax = validate_nanoda_v3_receipt(
            {"schema": NANODA_V3_MODULE_SCHEMA, **barrel, "axioms": ["Classical.choice"]},
            repo_root=REPO_ROOT,
        )
        self._assert_fail_closed(res_ax, "UNPERMITTED_OBSERVED_AXIOM")

    def test_v3_closure_missing_file_and_path_escape_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_name:
            base = Path(tmp_name).resolve()
            root = base / "repo"
            (root / "formal" / "Dao").mkdir(parents=True)
            for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                (root / "formal" / name).write_text(name, encoding="utf-8")
            outside = base / "Outside.lean"
            outside.write_text("theorem t : True := trivial\n", encoding="utf-8")
            (root / "formal" / "Dao" / "Esc.lean").symlink_to(outside)
            cases = {"Dao.Gap": "import Dao.Missing\n", "Dao.Leak": "import Dao.Esc\n"}
            for module, text in cases.items():
                (root / "formal" / "Dao" / f"{module.split('.')[1]}.lean").write_text(text, encoding="utf-8")

            def entry(module: str) -> dict:
                src = root / "formal" / "Dao" / f"{module.split('.')[1]}.lean"
                return {
                    "schema": NANODA_V3_MODULE_SCHEMA,
                    "module": module,
                    "source_sha256": hashlib.sha256(src.read_bytes()).hexdigest(),
                    "closure_sha256": "0" * 64,
                    "status": "IMPORT_ONLY",
                }

            self._assert_fail_closed(
                validate_nanoda_v3_receipt(entry("Dao.Gap"), repo_root=root), "CLOSURE_FILE_MISSING"
            )
            self._assert_fail_closed(
                validate_nanoda_v3_receipt(entry("Dao.Leak"), repo_root=root), "SOURCE_PATH_ESCAPE"
            )
            (root / "formal" / "lake-manifest.json").unlink()
            self._assert_fail_closed(
                validate_nanoda_v3_receipt(entry("Dao.Gap"), repo_root=root), "CLOSURE_FILE_MISSING"
            )

    def _claim(
        self,
        entry_or_bundle: dict | None,
        declaration: str,
        *,
        root: Path = REPO_ROOT,
        anchor: str | None = None,
    ) -> dict:
        parts = declaration.split(".")
        rel = anchor or next(  # the longest module prefix with a source file is the anchor
            r
            for r in ("formal/" + "/".join(parts[:end]) + ".lean" for end in range(len(parts), 1, -1))
            if (root / r).is_file()
        )
        return evaluate_claim(
            f"{declaration} has zero axioms.",
            anchor_paths=[rel],
            formal_declaration=declaration,
            formal_receipt=entry_or_bundle,
            repo_root=root,
        )

    def _assert_claim_blocked(self, res: dict, reason_code: str) -> None:
        self.assertEqual(res["verdict"], "BEI", res.get("findings"))
        self.assertTrue(res["blocks_action"])
        codes = {f.get("reason_code") for f in res.get("findings") or [] if isinstance(f, dict)}
        self.assertIn(reason_code, codes)
        contradicted = {
            f.get("reason_code")
            for f in res.get("findings") or []
            if isinstance(f, dict) and f.get("state") == "CONTRADICTED"
        }
        self.assertIn(reason_code, contradicted)

    def _toy_repo(self, base: Path) -> Path:
        """A tiny repo: Dao.Core.Foo (declarations), its child module Dao.Core.Foo.Bar, a barrel
        Dao.Core.Barrel, Dao.Gap importing a symlink loop Dao.Loop, and the three build inputs."""
        root = base / "repo"
        dao = root / "formal" / "Dao"
        core = dao / "Core"
        (core / "Foo").mkdir(parents=True)
        for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            (root / "formal" / name).write_text(name, encoding="utf-8")
        (core / "Foo.lean").write_text("theorem Dao.Core.Foo.thm : True := trivial\n", encoding="utf-8")
        (core / "Foo" / "Bar.lean").write_text(
            "import Dao.Core.Foo\ntheorem t : True := trivial\n", encoding="utf-8"
        )
        (core / "Barrel.lean").write_text("import Dao.Core.Foo\nimport Dao.Core.Foo.Bar\n", encoding="utf-8")
        (dao / "Loop.lean").symlink_to(dao / "Loop.lean")
        (dao / "Gap.lean").write_text("import Dao.Loop\n", encoding="utf-8")
        return root

    def _toy_entry(self, root: Path, module: str, status: str = "VERIFIED", **extra: object) -> dict:
        closure, closure_sha = _v3_compute_closure(root, module)
        src = root / "formal" / (module.replace(".", "/") + ".lean")
        entry: dict = {
            "schema": NANODA_V3_MODULE_SCHEMA,
            "module": module,
            "source_sha256": hashlib.sha256(src.read_bytes()).hexdigest(),
            "closure_sha256": closure_sha,
            "closure_modules": len(closure),
            "status": status,
        }
        if status != "IMPORT_ONLY":
            entry.update({"export_sha256": "a" * 64, "checked_declarations": 1, "axioms": []})
        entry.update(extra)
        return entry

    def test_v3_barrel_claimed_verified_fails_closed(self) -> None:
        _bundle, _open_rev, barrel = self._bound_entries()
        claimed = {
            "schema": NANODA_V3_MODULE_SCHEMA,
            **barrel,
            "status": "VERIFIED",
            "export_sha256": "a" * 64,
            "checked_declarations": 5,
            "axioms": [],
        }
        res = validate_nanoda_v3_receipt(claimed, repo_root=REPO_ROOT)
        self._assert_fail_closed(res, "BARREL_CLAIMED_VERIFIED", tampered=True)
        self._assert_claim_blocked(self._claim(claimed, _BARREL), "BARREL_CLAIMED_VERIFIED")

    def test_v3_import_only_with_checked_declarations_fails_closed(self) -> None:
        _bundle, _open_rev, barrel = self._bound_entries()
        for bad in (3, ["Dao.Core.someDecl"]):
            with self.subTest(bad=bad):
                sing = {"schema": NANODA_V3_MODULE_SCHEMA, **barrel, "checked_declarations": bad}
                res = validate_nanoda_v3_receipt(sing, repo_root=REPO_ROOT)
                self._assert_fail_closed(res, "IMPORT_ONLY_HAS_CHECKED_DECLARATIONS", tampered=True)
        for ok in (0, []):
            with self.subTest(ok=ok):
                sing = {"schema": NANODA_V3_MODULE_SCHEMA, **barrel, "checked_declarations": ok}
                res = validate_nanoda_v3_receipt(sing, repo_root=REPO_ROOT)
                self.assertEqual(res["reason_code"], "CALLER_DECLARED_DIGEST_CONSISTENT", res.get("detail"))
        self._assert_claim_blocked(
            self._claim({"schema": NANODA_V3_MODULE_SCHEMA, **barrel, "checked_declarations": 3}, _BARREL),
            "IMPORT_ONLY_HAS_CHECKED_DECLARATIONS",
        )

    def test_v3_duplicate_module_in_bundle_fails_closed(self) -> None:
        bundle, open_rev, barrel = self._bound_entries()
        dup = self._plural(bundle, [open_rev, barrel, copy.deepcopy(open_rev)])
        for target in (None, f"{_OPEN_REV}.openRevisionNonCapture"):
            with self.subTest(target=target):
                res = validate_nanoda_v3_receipt(dup, repo_root=REPO_ROOT, expected_target=target)
                self._assert_fail_closed(res, "DUPLICATE_MODULE_IN_BUNDLE", tampered=True)
        self._assert_claim_blocked(
            self._claim(dup, f"{_OPEN_REV}.openRevisionNonCapture"), "DUPLICATE_MODULE_IN_BUNDLE"
        )

    def test_v3_nested_mapping_proxy_float_rejected(self) -> None:
        from types import MappingProxyType

        bundle, open_rev, barrel = self._bound_entries()
        sing = {
            "schema": NANODA_V3_MODULE_SCHEMA,
            **open_rev,
            "extra": MappingProxyType({"score": 1 / 2}),
        }
        res = validate_nanoda_v3_receipt(sing, repo_root=REPO_ROOT)
        self.assertEqual(res["reason_code"], "FLOAT_REJECTED")

        # Float-free MappingProxyType must normalize cleanly in BOTH singular and plural bundles.
        sing_ok = MappingProxyType({
            "schema": NANODA_V3_MODULE_SCHEMA,
            **open_rev,
            "extra": MappingProxyType({"tag": "ok"}),
        })
        res_ok = validate_nanoda_v3_receipt(sing_ok, repo_root=REPO_ROOT)
        self.assertEqual(res_ok["reason_code"], "CALLER_DECLARED_DIGEST_CONSISTENT")

        plural_plain = self._plural(bundle, [open_rev, barrel])
        plural_proxy = MappingProxyType({
            **{k: v for k, v in plural_plain.items() if k != "modules"},
            "modules": [MappingProxyType(dict(open_rev)), MappingProxyType(dict(barrel))],
        })
        res_plural_ok = validate_nanoda_v3_receipt(plural_proxy, repo_root=REPO_ROOT)
        self.assertEqual(res_plural_ok["reason_code"], "CALLER_DECLARED_DIGEST_CONSISTENT")

        # Unsupported non-JSON container fails closed cleanly (no uncaught TypeError).
        bad_set = {
            "schema": NANODA_V3_MODULE_SCHEMA,
            **open_rev,
            "extra": {"a"},
        }
        res_set = validate_nanoda_v3_receipt(bad_set, repo_root=REPO_ROOT)
        self.assertEqual(res_set["reason_code"], "INVALID_RECEIPT_SCHEMA")

        # Cyclic dict fails closed cleanly on BOTH singular and bundle paths.
        cyclic_child: dict = {}
        cyclic_child["self"] = cyclic_child
        sing_cyclic = {
            "schema": NANODA_V3_MODULE_SCHEMA,
            **open_rev,
            "extra": cyclic_child,
        }
        res_sing_cyc = validate_nanoda_v3_receipt(sing_cyclic, repo_root=REPO_ROOT)
        self.assertEqual(res_sing_cyc["reason_code"], "INVALID_RECEIPT_SCHEMA")
        self.assertEqual(res_sing_cyc["verdict"], "WEI")

        bundle_cyclic = {
            "schema": NANODA_V3_BUNDLE_SCHEMA,
            "modules": [dict(open_rev)],
            "extra": cyclic_child,
            "digest_sha256": "0" * 64,
        }
        res_bundle_cyc = validate_nanoda_v3_receipt(bundle_cyclic, repo_root=REPO_ROOT)
        self.assertEqual(res_bundle_cyc["reason_code"], "INVALID_RECEIPT_SCHEMA")
        self.assertEqual(res_bundle_cyc["verdict"], "WEI")

        # Deeply nested container (> 64) fails closed cleanly instead of RecursionError.
        deep_node: dict = {"leaf": "ok"}
        for _ in range(70):
            deep_node = {"next": deep_node}
        sing_deep = {"schema": NANODA_V3_MODULE_SCHEMA, **open_rev, "extra": deep_node}
        res_deep = validate_nanoda_v3_receipt(sing_deep, repo_root=REPO_ROOT)
        self.assertEqual(res_deep["reason_code"], "INVALID_RECEIPT_SCHEMA")

        # Unpaired Unicode surrogate ("\ud800") fails closed cleanly on BOTH singular and bundle paths.
        surrogate = "\ud800"
        sing_surr = {"schema": NANODA_V3_MODULE_SCHEMA, **open_rev, "extra": surrogate}
        res_sing_surr = validate_nanoda_v3_receipt(sing_surr, repo_root=REPO_ROOT)
        self.assertEqual(res_sing_surr["reason_code"], "INVALID_RECEIPT_SCHEMA")

        sing_surr_key = {"schema": NANODA_V3_MODULE_SCHEMA, **open_rev, surrogate: "v"}
        res_sing_surr_key = validate_nanoda_v3_receipt(sing_surr_key, repo_root=REPO_ROOT)
        self.assertEqual(res_sing_surr_key["reason_code"], "INVALID_RECEIPT_SCHEMA")

        bundle_surr = {
            "schema": NANODA_V3_BUNDLE_SCHEMA,
            "modules": [dict(open_rev)],
            "extra": surrogate,
            "digest_sha256": "0" * 64,
        }
        res_bundle_surr = validate_nanoda_v3_receipt(bundle_surr, repo_root=REPO_ROOT)
        self.assertEqual(res_bundle_surr["reason_code"], "INVALID_RECEIPT_SCHEMA")

        # Non-cyclic shared dict DAG remains valid on both singular and bundle paths.
        shared_meta = {"tag": "ok"}
        sing_dag = {
            "schema": NANODA_V3_MODULE_SCHEMA,
            **open_rev,
            "meta_a": shared_meta,
            "meta_b": shared_meta,
        }
        res_dag = validate_nanoda_v3_receipt(sing_dag, repo_root=REPO_ROOT)
        self.assertEqual(res_dag["reason_code"], "CALLER_DECLARED_DIGEST_CONSISTENT")

    def test_v3_axiom_policy_rejects_nonstandard_axioms_even_when_not_strict(self) -> None:
        _bundle, open_rev, barrel = self._bound_entries()
        for entry in (open_rev, barrel):
            sing = {"schema": NANODA_V3_MODULE_SCHEMA, **entry, "axioms": ["sorryAx"]}
            with self.subTest(module=entry["module"]):
                for strict in (True, False):
                    res = validate_nanoda_v3_receipt(sing, repo_root=REPO_ROOT, require_zero_axioms=strict)
                    self._assert_fail_closed(res, "UNPERMITTED_OBSERVED_AXIOM")
                    self.assertIn("sorryAx", res["detail"])
        standard = {"schema": NANODA_V3_MODULE_SCHEMA, **open_rev, "axioms": ["Classical.choice", "propext"]}
        loose = validate_nanoda_v3_receipt(standard, repo_root=REPO_ROOT, require_zero_axioms=False)
        self.assertEqual(loose["reason_code"], "CALLER_DECLARED_DIGEST_CONSISTENT", loose.get("detail"))
        strict_res = validate_nanoda_v3_receipt(standard, repo_root=REPO_ROOT, require_zero_axioms=True)
        self._assert_fail_closed(strict_res, "UNPERMITTED_OBSERVED_AXIOM")
        mixed = {**standard, "axioms": ["Classical.choice", "Dao.myAxiom"]}
        mixed_res = validate_nanoda_v3_receipt(mixed, repo_root=REPO_ROOT, require_zero_axioms=False)
        self._assert_fail_closed(mixed_res, "UNPERMITTED_OBSERVED_AXIOM")
        self.assertIn("Dao.myAxiom", mixed_res["detail"])
        self._assert_claim_blocked(
            self._claim({"schema": NANODA_V3_MODULE_SCHEMA, **open_rev, "axioms": ["sorryAx"]},
                        f"{_OPEN_REV}.openRevisionNonCapture"),
            "UNPERMITTED_OBSERVED_AXIOM",
        )

    def test_v3_closure_and_barrel_failures_block_end_to_end(self) -> None:
        bundle, open_rev, barrel = self._bound_entries()
        decl = f"{_OPEN_REV}.openRevisionNonCapture"
        stale_closure = {"schema": NANODA_V3_MODULE_SCHEMA, **open_rev, "closure_sha256": "0" * 64}
        self._assert_claim_blocked(self._claim(stale_closure, decl), "CLOSURE_SHA256_MISMATCH")
        bad_count = {
            "schema": NANODA_V3_MODULE_SCHEMA, **open_rev, "closure_modules": open_rev["closure_modules"] + 1
        }
        self._assert_claim_blocked(self._claim(bad_count, decl), "CLOSURE_MODULES_MISMATCH")
        self._assert_claim_blocked(
            self._claim(self._plural(bundle, [bad_count]), decl), "CLOSURE_MODULES_MISMATCH"
        )
        spoof = {
            "schema": NANODA_V3_MODULE_SCHEMA,
            "module": _OPEN_REV,
            "source_sha256": open_rev["source_sha256"],
            "closure_sha256": open_rev["closure_sha256"],
            "status": "IMPORT_ONLY",
        }
        self._assert_claim_blocked(self._claim(spoof, _OPEN_REV), "IMPORT_ONLY_NOT_BARREL")
        child = {"schema": NANODA_V3_MODULE_SCHEMA, **barrel}
        self._assert_claim_blocked(self._claim(child, "Dao.Core.UnverifiedChild.thm"), "TARGET_MODULE_MISMATCH")

    def test_v3_symlink_loop_and_unreadable_sources_fail_closed(self) -> None:
        from unittest import mock

        with tempfile.TemporaryDirectory() as tmp_name:
            root = self._toy_repo(Path(tmp_name).resolve())
            loop = {
                "schema": NANODA_V3_MODULE_SCHEMA,
                "module": "Dao.Loop",
                "source_sha256": "0" * 64,
                "closure_sha256": "0" * 64,
                "status": "IMPORT_ONLY",
            }
            self._assert_fail_closed(validate_nanoda_v3_receipt(loop, repo_root=root), "SOURCE_FILE_MISSING")
            checked_loop = {**loop, "status": "VERIFIED", "export_sha256": "a" * 64,
                            "checked_declarations": 1, "axioms": []}
            self._assert_fail_closed(
                validate_nanoda_v3_receipt(checked_loop, repo_root=root), "SOURCE_FILE_MISSING"
            )
            gap_src = root / "formal" / "Dao" / "Gap.lean"
            gap = {**loop, "module": "Dao.Gap", "source_sha256": hashlib.sha256(gap_src.read_bytes()).hexdigest()}
            self._assert_fail_closed(validate_nanoda_v3_receipt(gap, repo_root=root), "CLOSURE_FILE_MISSING")
            self._assert_claim_blocked(self._claim(gap, "Dao.Gap", root=root), "CLOSURE_FILE_MISSING")

        # An unreadable (PermissionError) module source in the real tree fails closed too.
        _bundle, open_rev, _barrel = self._bound_entries()
        sing = {"schema": NANODA_V3_MODULE_SCHEMA, **open_rev}
        real_read = Path.read_bytes

        def deny(path: Path) -> bytes:
            if path.name == "OpenRevision.lean":
                raise PermissionError(13, "Permission denied", str(path))
            return real_read(path)

        with mock.patch.object(Path, "read_bytes", deny):
            res = validate_nanoda_v3_receipt(sing, repo_root=REPO_ROOT)
        self._assert_fail_closed(res, "SOURCE_FILE_MISSING")

    def test_v3_verified_module_never_covers_a_child_module_file(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_name:
            root = self._toy_repo(Path(tmp_name).resolve())
            foo = self._toy_entry(root, "Dao.Core.Foo")
            own = validate_nanoda_v3_receipt(foo, repo_root=root, expected_target="Dao.Core.Foo.thm")
            self.assertEqual(own["reason_code"], "CALLER_DECLARED_DIGEST_CONSISTENT", own.get("detail"))
            for target in ("Dao.Core.Foo.Bar", "Dao.Core.Foo.Bar.t"):
                with self.subTest(target=target):
                    res = validate_nanoda_v3_receipt(foo, repo_root=root, expected_target=target)
                    self._assert_fail_closed(res, "TARGET_MODULE_MISMATCH")
                    self.assertIn("Dao.Core.Foo.Bar", res["detail"])
                    plural = {
                        "schema": NANODA_V3_BUNDLE_SCHEMA,
                        "modules": [{k: v for k, v in foo.items() if k != "schema"}],
                    }
                    plural["digest_sha256"] = _bundle_digest(plural)
                    res_plural = validate_nanoda_v3_receipt(plural, repo_root=root, expected_target=target)
                    self._assert_fail_closed(res_plural, "TARGET_MODULE_MISMATCH")
            self._assert_claim_blocked(self._claim(foo, "Dao.Core.Foo.Bar.t", root=root), "TARGET_MODULE_MISMATCH")

            # A toy barrel recorded as VERIFIED is caught in the other direction.
            barrel_claim = self._toy_entry(root, "Dao.Core.Barrel")
            self._assert_fail_closed(
                validate_nanoda_v3_receipt(barrel_claim, repo_root=root), "BARREL_CLAIMED_VERIFIED", tampered=True
            )

    def test_v3_invalid_imported_module_name_blocks_end_to_end(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_name:
            root = self._toy_repo(Path(tmp_name).resolve())
            odd = root / "formal" / "Dao" / "Core" / "Odd.lean"
            odd.write_text("import Dao.Core.\u00aba-b\u00bb\ntheorem x : True := trivial\n", encoding="utf-8")
            entry = {
                "schema": NANODA_V3_MODULE_SCHEMA,
                "module": "Dao.Core.Odd",
                "source_sha256": hashlib.sha256(odd.read_bytes()).hexdigest(),
                "closure_sha256": "0" * 64,
                "export_sha256": "a" * 64,
                "status": "VERIFIED",
                "checked_declarations": 1,
                "axioms": [],
            }
            res = validate_nanoda_v3_receipt(entry, repo_root=root)
            self._assert_fail_closed(res, "INVALID_CLOSURE_MODULE_NAME")
            self.assertIn("INVALID_CLOSURE_MODULE_NAME", NANODA_V3_CONTRADICTED_REASON_CODES)
            barrel_like = {k: entry[k] for k in ("schema", "module", "source_sha256", "closure_sha256")}
            res_io = validate_nanoda_v3_receipt({**barrel_like, "status": "IMPORT_ONLY"}, repo_root=root)
            self._assert_fail_closed(res_io, "INVALID_CLOSURE_MODULE_NAME")
            self._assert_claim_blocked(
                self._claim(entry, "Dao.Core.Odd.x", root=root), "INVALID_CLOSURE_MODULE_NAME"
            )
            # A malformed primary module name stays a schema problem, not a closure one.
            bad_primary = validate_nanoda_v3_receipt({**entry, "module": "Dao.Core.\u00aba-b\u00bb"}, repo_root=root)
            self.assertEqual(bad_primary["reason_code"], "INVALID_MODULE_NAME")

    def test_v3_child_module_symlink_loop_blocks_coverage(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_name:
            root = self._toy_repo(Path(tmp_name).resolve())
            loop = root / "formal" / "Dao" / "Core" / "Foo" / "Loop.lean"
            loop.symlink_to(loop)
            self.assertFalse(loop.is_file())  # Python 3.11 hides ELOOP here; stat() does not
            foo = self._toy_entry(root, "Dao.Core.Foo")
            target = "Dao.Core.Foo.Loop.x"
            res = validate_nanoda_v3_receipt(foo, repo_root=root, expected_target=target)
            self._assert_fail_closed(res, "TARGET_MODULE_MISMATCH")
            self.assertIn("Dao.Core.Foo.Loop", res["detail"])
            plural = {
                "schema": NANODA_V3_BUNDLE_SCHEMA,
                "modules": [{k: v for k, v in foo.items() if k != "schema"}],
            }
            plural["digest_sha256"] = _bundle_digest(plural)
            res_plural = validate_nanoda_v3_receipt(plural, repo_root=root, expected_target=target)
            self._assert_fail_closed(res_plural, "TARGET_MODULE_MISMATCH")
            # A child path that is genuinely absent still lets the module cover its declaration.
            own = validate_nanoda_v3_receipt(foo, repo_root=root, expected_target="Dao.Core.Foo.Absent.x")
            self.assertEqual(own["reason_code"], "CALLER_DECLARED_DIGEST_CONSISTENT", own.get("detail"))

    def test_unresolvable_anchor_and_repo_root_block_without_raising(self) -> None:
        from mirror.evidence_packet import FORMAL_PATH_UNRESOLVABLE, acquire_formal_packet

        with tempfile.TemporaryDirectory() as tmp_name:
            base = Path(tmp_name).resolve()
            root = self._toy_repo(base)
            # Looping primary anchor (formal/Dao/Loop.lean -> itself).
            res = self._claim(None, "Dao.Loop.x", root=root, anchor="formal/Dao/Loop.lean")
            self._assert_claim_blocked(res, FORMAL_PATH_UNRESOLVABLE)
            loop_entry = {
                "schema": NANODA_V3_MODULE_SCHEMA,
                "module": "Dao.Loop",
                "source_sha256": "0" * 64,
                "closure_sha256": "0" * 64,
                "status": "IMPORT_ONLY",
            }
            res_receipt = self._claim(loop_entry, "Dao.Loop.x", root=root, anchor="formal/Dao/Loop.lean")
            self._assert_claim_blocked(res_receipt, FORMAL_PATH_UNRESOLVABLE)

            # Looping repo root.
            root_loop = base / "root-loop"
            root_loop.symlink_to(root_loop)
            res_root = self._claim(loop_entry, "Dao.Loop.x", root=root_loop, anchor="formal/Dao/Loop.lean")
            self._assert_claim_blocked(res_root, FORMAL_PATH_UNRESOLVABLE)
            v3_root = validate_nanoda_v3_receipt(loop_entry, repo_root=root_loop)
            self._assert_fail_closed(v3_root, "CLOSURE_FILE_MISSING")
            packet = acquire_formal_packet(
                ["formal/Dao/Loop.lean"], declaration="Dao.Loop.x", receipt=loop_entry, repo_root=root_loop
            )
            self.assertEqual(packet.evidence, "conflict")
            self.assertIn(FORMAL_PATH_UNRESOLVABLE, {c.code for c in packet.conflicts})

    def test_v3_barrel_only_bundle_vouches_for_no_proof(self) -> None:
        from mirror.evidence_packet import acquire_formal_packet

        bundle, _open_rev, barrel = self._bound_entries()
        res = validate_nanoda_v3_receipt(self._plural(bundle, [barrel]), repo_root=REPO_ROOT)
        self.assertEqual(res["verdict"], "WEI")
        self.assertEqual(res["exit_code"], 2)
        self.assertFalse(res["blocks_action"])
        self.assertEqual(res["reason_code"], "NO_VERIFIED_MODULES_IN_BUNDLE")
        self.assertEqual(res["proof_standing"], "SUPPLIED_UNVERIFIED")
        self.assertEqual(res["validated_modules"], [])
        self.assertEqual(res["import_only_modules"], [_BARREL])

        # A clean barrel receipt reaching the evidence packet is flagged as not proof-checked.
        packet = acquire_formal_packet(
            ["formal/Dao/Core.lean"],
            declaration=_BARREL,
            receipt={"schema": NANODA_V3_MODULE_SCHEMA, **barrel},
            repo_root=REPO_ROOT,
        )
        self.assertEqual(packet.formal.proof_standing, "DIGEST_CONSISTENT")
        self.assertIn("IMPORT_ONLY_BARREL_NOT_PROOF_CHECKED", packet.formal.coverage_gaps)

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
