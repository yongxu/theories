"""Deterministic stdlib unit tests for mirror/empirical_status.py.

Zero floating-point math. Zero bare `assert` statements (safe under `python3 -B -O`).
"""

from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror import empirical_status as es  # noqa: E402
from mirror import machine_check_log as mcl  # noqa: E402
from mirror import shengsheng_thermometer as sst  # noqa: E402


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


class TestEmpiricalStatus(unittest.TestCase):
    def test_ast_zero_bare_asserts_zero_floats(self) -> None:
        targets = (
            REPO_ROOT / "mirror" / "verifiers" / "empirical_status.py",
            Path(__file__),
        )
        for path in targets:
            tree = ast.parse(path.read_text(encoding="utf-8"))
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            floats = [
                n.value
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            float_calls = [
                n
                for n in ast.walk(tree)
                if isinstance(n, ast.Call)
                and isinstance(n.func, ast.Name)
                and n.func.id == "float"
            ]
            self.assertEqual(asserts, [], str(path))
            self.assertEqual(floats, [], str(path))
            self.assertEqual(float_calls, [], str(path))

    def test_all_committed_status_manifests_verify(self) -> None:
        # Explicit allowlist of manifests not in the v1 schema (strictly fail-closed for anything
        # else). Their recorded digests are still checked below. None: no schema field.
        audit = "empirical-audit-status/v1"
        non_v1_allowlist = {
            "empirical/external/t1-09-open-ontology-supply-v1/status.json": audit,
            "empirical/mirror/projection-loss-audit-v1/status.json": audit,
            "empirical/mirror/reversible-undo-audit-v1/status.json": audit,
            "empirical/synthetic/compression-frontiers-v1/status.json": None,
            "empirical/synthetic/n1-05-race-exit-v1/status.json": audit,
            "empirical/synthetic/self-keeping-census-v1/status.json": None,
            "empirical/synthetic/signal-channel-emergence-v1/status.json": None,
            "empirical/synthetic/signal-origin-census-v1/status.json": None,
            "empirical/synthetic/t1-15-constrained-authority-v1/status.json": audit,
        }
        status_files = sorted((REPO_ROOT / "empirical").rglob("status.json"))
        self.assertGreaterEqual(len(status_files), 25)
        for sp in status_files:
            rel = sp.relative_to(REPO_ROOT).as_posix()
            if rel in non_v1_allowlist:
                payload = json.loads(sp.read_text(encoding="utf-8"))
                self.assertEqual(
                    payload.get("schema"),
                    non_v1_allowlist[rel],
                    f"{rel}: unexpected non-v1 schema",
                )
                for key, digest in payload.items():
                    if not key.endswith("_sha256"):
                        continue
                    name = key.removesuffix("_sha256")
                    named = payload.get(f"{name}_path")
                    if named is None and name == "freeze_spec":
                        named = (sp.parent / "FREEZE-SPEC.json").relative_to(REPO_ROOT).as_posix()
                    self.assertIsNotNone(named, f"{rel}: {key} names no file")
                    actual = hashlib.sha256((REPO_ROOT / named).read_bytes()).hexdigest()
                    self.assertEqual(actual, digest, f"{rel}: {key} does not match {named}")
                continue
            res = es.verify_status_manifest(sp, REPO_ROOT)
            self.assertTrue(res.valid, f"{res.status_path}: {res.reason_code} — {res.detail}")
            self.assertEqual(res.reason_code, "OK")
            self.assertEqual(res.mismatches, ())

    def test_tampered_manifest_digest_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            exp = root / "empirical" / "demo"
            exp.mkdir(parents=True)
            (exp / "RESULTS.md").write_text("# Results\nDEFEATED\n", encoding="utf-8")
            manifest = es.build_status_manifest(
                experiment_id="DEMO-1",
                standing="author-built",
                overall_verdict="DEFEATED",
                results_path="empirical/demo/RESULTS.md",
                repo_root=root,
            )
            manifest["overall_verdict"] = "PASS"
            sp = es.write_status_manifest(manifest, exp / "status.json")
            res = es.verify_status_manifest(sp, root)
            self.assertFalse(res.valid)
            self.assertEqual(res.reason_code, "MANIFEST_DIGEST_TAMPERED")

    def test_results_hash_mismatch_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            exp = root / "empirical" / "demo"
            exp.mkdir(parents=True)
            rp = exp / "RESULTS.md"
            rp.write_text("# Results\nOriginal\n", encoding="utf-8")
            manifest = es.build_status_manifest(
                experiment_id="DEMO-2",
                standing="external-world",
                overall_verdict="PASS",
                results_path="empirical/demo/RESULTS.md",
                repo_root=root,
            )
            sp = es.write_status_manifest(manifest, exp / "status.json")
            rp.write_text("# Results\nTampered\n", encoding="utf-8")
            res = es.verify_status_manifest(sp, root)
            self.assertFalse(res.valid)
            self.assertEqual(res.reason_code, "RESULTS_SHA256_MISMATCH")

    def test_data_subdir_resolution_and_lock_tamper(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            exp = root / "empirical" / "demo"
            (exp / "data").mkdir(parents=True)
            (exp / "RESULTS.md").write_text("# Results\n", encoding="utf-8")
            data_bytes = b'{"k": 1}\n'
            data_file = exp / "data" / "corpus.json"
            data_file.write_bytes(data_bytes)
            freeze = {"files_sha256": {"corpus.json": _sha256_bytes(data_bytes)}}
            fp = exp / "FREEZE-SPEC.json"
            fp.write_text(json.dumps(freeze), encoding="utf-8")
            manifest = es.build_status_manifest(
                experiment_id="DEMO-DATA",
                standing="external-world",
                overall_verdict="PARTIAL",
                results_path="empirical/demo/RESULTS.md",
                freeze_spec_path="empirical/demo/FREEZE-SPEC.json",
                repo_root=root,
            )
            sp = es.write_status_manifest(manifest, exp / "status.json")
            ok_res = es.verify_status_manifest(sp, root)
            self.assertTrue(ok_res.valid, ok_res.detail)
            self.assertEqual(ok_res.freeze_files_verified, 1)

            data_file.write_bytes(b'{"k": 2}\n')
            bad_res = es.verify_status_manifest(sp, root)
            self.assertFalse(bad_res.valid)
            self.assertEqual(bad_res.reason_code, "FREEZE_LOCK_VERIFICATION_FAILED")

    def test_declared_vs_undeclared_private_file(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            exp = root / "empirical" / "demo"
            exp.mkdir(parents=True)
            (exp / "RESULTS.md").write_text("# Results\n", encoding="utf-8")
            dummy_sha = "a" * 64
            (exp / "FREEZE-SPEC.json").write_text(
                json.dumps({"sha256": {"private_schedule.json": dummy_sha}}),
                encoding="utf-8",
            )
            undeclared = es.build_status_manifest(
                experiment_id="DEMO-PRIV-BAD",
                standing="external-model",
                overall_verdict="WITHDRAW",
                results_path="empirical/demo/RESULTS.md",
                freeze_spec_path="empirical/demo/FREEZE-SPEC.json",
                repo_root=root,
            )
            sp_bad = es.write_status_manifest(undeclared, exp / "status.json")
            res_bad = es.verify_status_manifest(sp_bad, root)
            self.assertFalse(res_bad.valid)
            self.assertEqual(res_bad.reason_code, "FREEZE_LOCK_VERIFICATION_FAILED")

            declared = es.build_status_manifest(
                experiment_id="DEMO-PRIV-OK",
                standing="external-model",
                overall_verdict="WITHDRAW",
                results_path="empirical/demo/RESULTS.md",
                freeze_spec_path="empirical/demo/FREEZE-SPEC.json",
                external_private_files=["private_schedule.json"],
                repo_root=root,
            )
            sp_ok = es.write_status_manifest(declared, exp / "status.json")
            res_ok = es.verify_status_manifest(sp_ok, root)
            self.assertTrue(res_ok.valid, res_ok.detail)
            self.assertEqual(res_ok.external_private_files_skipped, ("private_schedule.json",))

    def test_omitted_erratum_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            exp = root / "empirical" / "demo"
            exp.mkdir(parents=True)
            (exp / "RESULTS.md").write_text("# Results\n", encoding="utf-8")
            (exp / "ERRATUM.md").write_text("# Erratum\nRetracted.\n", encoding="utf-8")
            omitted = es.build_status_manifest(
                experiment_id="DEMO-ERR-OMIT",
                standing="author-built",
                overall_verdict="PARTIAL",
                results_path="empirical/demo/RESULTS.md",
                repo_root=root,
            )
            sp = es.write_status_manifest(omitted, exp / "status.json")
            res_bad = es.verify_status_manifest(sp, root)
            self.assertFalse(res_bad.valid)
            self.assertEqual(res_bad.reason_code, "ERRATUM_OMITTED_FROM_MANIFEST")

            with_erratum = es.build_status_manifest(
                experiment_id="DEMO-ERR-OK",
                standing="author-built",
                overall_verdict="PARTIAL",
                results_path="empirical/demo/RESULTS.md",
                erratum_path="empirical/demo/ERRATUM.md",
                repo_root=root,
            )
            es.write_status_manifest(with_erratum, sp)
            res_ok = es.verify_status_manifest(sp, root)
            self.assertTrue(res_ok.valid, res_ok.detail)
            self.assertTrue(res_ok.erratum_present)

    def test_quarantine_flag_and_float_rejection(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            exp = root / "empirical" / "demo"
            exp.mkdir(parents=True)
            (exp / "RESULTS.md").write_text("# Results\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                es.build_status_manifest(
                    experiment_id="DEMO-Q",
                    standing="external-world",
                    overall_verdict="QUARANTINED",
                    results_path="empirical/demo/RESULTS.md",
                    quarantined=False,
                    repo_root=root,
                )
            bad_json = exp / "status.json"
            bad_json.write_text('{"schema":"empirical-verdict-manifest/v1","score":1.5}\n', encoding="utf-8")
            res = es.verify_status_manifest(bad_json, root)
            self.assertFalse(res.valid)
            self.assertEqual(res.reason_code, "STATUS_MANIFEST_INVALID_JSON")

    def test_mir_rri_2_and_machine_check_freeze_sweeps_intact(self) -> None:
        rri2 = sst.verify_mir_rri_2_honest_defeat(REPO_ROOT)
        self.assertTrue(rri2["freeze_integrity_ok"], str(rri2))
        self.assertTrue(rri2["honest_defeat_preserved"], str(rri2))

        sweeps = mcl.collect_freeze_sweeps(REPO_ROOT, mcl.DEFAULT_FREEZE_SPECS)
        self.assertEqual(len(sweeps), len(mcl.DEFAULT_FREEZE_SPECS))
        for row in sweeps:
            self.assertEqual(row["status"], "PASS", str(row))


if __name__ == "__main__":
    unittest.main()
