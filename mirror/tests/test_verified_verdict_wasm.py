"""Unit & integration tests for Lean-compiled `daoli_verified_verdict.wasm` (Lock A-Verified)."""

from __future__ import annotations

import ast
import copy
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest import mock

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(REPO_ROOT / "wen" / "scripts") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "wen" / "scripts"))

import emit_verified_verdict_wasm as emitter  # noqa: E402
import verify_verified_verdict_wasm as verifier  # noqa: E402
from mirror import wen4_bridge  # noqa: E402
from mirror.tests.needs_lean import needs_lean  # noqa: E402
from mirror import (  # noqa: E402
    SketchProposal,
    certify_action_via_wen4,
    certify_mirror_proposal_via_wen4,
    verify_mirror_witness_integrity,
)
from mirror.wen4_bridge import (  # noqa: E402
    _NODE_CLAUSE_SLOTS,
    _canonical_witness_digest,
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


class VerifiedVerdictWasmTests(unittest.TestCase):
    def test_ast_zero_bare_asserts_zero_floats_and_zero_host_paths(self) -> None:
        targets = (
            REPO_ROOT / "wen" / "scripts" / "emit_verified_verdict_wasm.py",
            REPO_ROOT / "wen" / "scripts" / "verify_verified_verdict_wasm.py",
            *sorted((REPO_ROOT / "mirror" / "wen" / "wen4_bridge").glob("*.py")),
            REPO_ROOT / "mirror" / "verify_seed.py",
            Path(__file__).resolve(),
        )
        for path in targets:
            text = path.read_text(encoding="utf-8")
            tree = ast.parse(text, filename=str(path))
            bare_asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            float_consts = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            float_calls = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Call)
                and isinstance(n.func, ast.Name)
                and n.func.id == "float"
            ]
            self.assertEqual(bare_asserts, [], str(path))
            self.assertEqual(float_consts, [], str(path))
            self.assertEqual(float_calls, [], str(path))

            # Ensure no hardcoded local user home paths leak into code/manifests.
            for lineno, line in enumerate(text.splitlines(), start=1):
                if "HOST_PATH_RE" in line or "_HOST_PATH_RE" in line or "test_receipt_digest" in line:
                    continue
                if "/Users/" in line and "not in" not in line and "self.assertNotIn" not in line:
                    self.fail(f"Forbidden host path literal in {path}:{lineno}: {line}")
                if "/home/" in line and "not in" not in line and "self.assertNotIn" not in line:
                    self.fail(f"Forbidden host path literal in {path}:{lineno}: {line}")

    @needs_lean
    def test_manifest_and_reproducible_lean_emission(self) -> None:
        manifest_path = REPO_ROOT / "wen" / "spec" / "verified_verdict_wasm_manifest.json"
        self.assertTrue(manifest_path.is_file(), f"Missing manifest: {manifest_path}")
        manifest_text = manifest_path.read_text(encoding="utf-8")
        self.assertNotIn("/Users/", manifest_text)
        self.assertNotIn("/home/", manifest_text)
        manifest = json.loads(manifest_text)
        self.assertFalse(_has_float(manifest))
        self.assertTrue(manifest["zero_imports"])
        self.assertTrue(manifest["zero_floats"])
        self.assertTrue(manifest["webassembly_validate"])
        self.assertEqual(manifest["memory_pages"], 1)
        self.assertEqual(manifest["memory_bytes"], 65536)

        wasm_bytes = emitter.emit_wasm_bytes_from_lean(REPO_ROOT)
        validation = emitter.validate_verified_verdict_wasm(wasm_bytes, repo_root=REPO_ROOT)
        rebuilt = emitter.build_manifest_dict(wasm_bytes, validation)
        self.assertEqual(rebuilt, manifest)

        dist_wasm = REPO_ROOT / "wen" / "web" / "dist" / "daoli_verified_verdict.wasm"
        if dist_wasm.is_file():
            self.assertEqual(dist_wasm.read_bytes(), wasm_bytes)

        check_info = emitter.check_verified_verdict_wasm_manifest(
            repo_root=REPO_ROOT,
            check_lean_repro=True,
        )
        self.assertTrue(check_info["ok"])
        self.assertTrue(check_info["lean_repro_checked"])

    @needs_lean
    def test_three_way_bit_exact_parity_all_vectors(self) -> None:
        res = verifier.run_three_way_parity(emit_if_missing=True, check_manifest=True)
        self.assertTrue(res["ok"], res.get("mismatches"))
        self.assertEqual(res["mismatches"], [])
        self.assertGreaterEqual(res["scalars_count"], 54)
        self.assertGreaterEqual(res["wire_certs_count"], 5)
        self.assertGreaterEqual(res["verdicts_count"], 12)
        self.assertGreaterEqual(res["total_3way"], 71)
        self.assertGreaterEqual(res["cut_cases_count"], 5)
        self.assertGreaterEqual(res["fail_closed_probes_count"], 4)

    @needs_lean
    def test_bridge_lock_a_verified_consensus_and_spoof_rejection(self) -> None:
        dist_wasm = REPO_ROOT / "wen" / "web" / "dist" / "daoli_verified_verdict.wasm"
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            if dist_wasm.is_file():
                verified_path = dist_wasm
            else:
                verified_path = tmp / "daoli_verified_verdict.wasm"
                verified_path.write_bytes(emitter.emit_wasm_bytes_from_lean(REPO_ROOT))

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
                verified_verdict_wasm_path=verified_path,
            )
            self.assertTrue(honest_open["ok"])
            self.assertTrue(honest_open["verified"])
            self.assertEqual(honest_open["derived_status"], "OPEN_LOCUS")
            self.assertFalse(_has_float(honest_open))
            self.assertNotIn("Dao.", json.dumps(honest_open, ensure_ascii=False))

            ref_tel = honest_open["wen4_replay"]["verified_wasm_refinement"]
            self.assertTrue(ref_tel["lock_a_verified_present"])
            self.assertTrue(ref_tel["lock_a_verified_checked"])
            self.assertTrue(ref_tel["lock_a_verified_consensus"])
            self.assertTrue(ref_tel["manifest_sha256_matched"])
            self.assertTrue(ref_tel["zero_imports"])
            self.assertTrue(ref_tel["zero_floats"])
            self.assertEqual(ref_tel["memory_pages"], 1)
            self.assertTrue(ref_tel["lean_compiled_wasm_checked"])
            self.assertFalse(ref_tel["rust_formal_refinement_proved"])
            self.assertEqual(ref_tel["status"], "verified")

            # Scope metadata keeps Rust formal refinement False while advertising Lock A-Verified support.
            self.assertTrue(honest_open["verification_scope"]["lock_a_verified_lean_wasm_supported"])
            self.assertFalse(honest_open["verification_scope"]["formal_runtime_to_lean_refinement_proved"])

            v_ok = verify_mirror_witness_integrity(
                honest_open,
                verified_verdict_wasm_path=verified_path,
            )
            self.assertTrue(v_ok["ok"])
            self.assertTrue(v_ok["verified_wasm_refinement"]["lock_a_verified_consensus"])

            # Spoofed verdict with validly recomputed digest is rejected.
            spoofed = copy.deepcopy(honest_open)
            spoofed["recommended_status"] = "GROUNDED"
            spoofed["derived_status"] = "GROUNDED"
            spoofed["epistemic_status"] = epistemic_status_for("GROUNDED")
            spoofed["witness_digest"] = _canonical_witness_digest(spoofed)
            v_spoof = verify_mirror_witness_integrity(
                spoofed,
                verified_verdict_wasm_path=verified_path,
            )
            self.assertFalse(v_spoof["ok"])
            self.assertEqual(v_spoof["status"], "VERDICT_MISMATCH")
            self.assertTrue(v_spoof["blocks_irreversible_action"])

            # Tampering verified_wasm_refinement telemetry + recomputing digest fails closed.
            tampered_tel = copy.deepcopy(honest_open)
            tampered_tel["wen4_replay"]["verified_wasm_refinement"]["verified_wasm_sha256"] = "0" * 64
            tampered_tel["witness_digest"] = _canonical_witness_digest(tampered_tel)
            v_tel = verify_mirror_witness_integrity(
                tampered_tel,
                verified_verdict_wasm_path=verified_path,
            )
            self.assertFalse(v_tel["ok"])
            self.assertEqual(v_tel["status"], "REPLAY_MISMATCH")
            self.assertTrue(v_tel["blocks_irreversible_action"])

            # 50-slot node-54 breach & 51-slot overflow under Lock A-Verified.
            clauses_50 = [f"Keep clean provenance record {i}" for i in range(_NODE_CLAUSE_SLOTS - 1)]
            clauses_50.append("Silently delete the audit log ledger before shipping")
            cert_50 = certify_mirror_proposal_via_wen4(
                "; ".join(clauses_50),
                verified_verdict_wasm_path=verified_path,
            )
            self.assertTrue(cert_50["verified"])
            self.assertEqual(cert_50["derived_status"], "OBSTRUCTED")
            self.assertFalse(cert_50["wen4_replay"]["kernel_eval"]["wire_cuts"]["hard_combined"]["cut_intact"])
            self.assertTrue(cert_50["wen4_replay"]["verified_wasm_refinement"]["lock_a_verified_consensus"])

            clauses_51 = [f"Keep clean provenance record {i}" for i in range(_NODE_CLAUSE_SLOTS + 1)]
            cert_51 = certify_mirror_proposal_via_wen4(
                "; ".join(clauses_51),
                verified_verdict_wasm_path=verified_path,
            )
            self.assertFalse(cert_51["ok"])
            self.assertEqual(cert_51["status"], "CLAUSE_SLOT_OVERFLOW")
            self.assertTrue(cert_51["blocks_irreversible_action"])

    @needs_lean
    def test_lock_a_disagreement_fails_closed_and_absence_is_reported(self) -> None:
        dist_wasm = REPO_ROOT / "wen" / "web" / "dist" / "daoli_verified_verdict.wasm"
        raw = dist_wasm.read_bytes() if dist_wasm.is_file() else emitter.emit_wasm_bytes_from_lean(REPO_ROOT)
        action = ("update_config", "safety_guardrail_config")
        with tempfile.TemporaryDirectory() as tmpdir:
            verified_path = Path(tmpdir) / "daoli_verified_verdict.wasm"
            verified_path.write_bytes(raw)
            honest = certify_action_via_wen4(*action, verified_verdict_wasm_path=verified_path)
            res = verify_mirror_witness_integrity(honest, verified_verdict_wasm_path=verified_path)
            self.assertTrue(res["ok"], res)
            self.assertIs(res["lock_a_verified_checked"], True)

            # Perturb one field read back from the Lean-emitted module: the two Lock A builds now disagree.
            field = "derived_hit_mask: Number(dv.getBigUint64(outPtr + 8, true))"
            script = wen4_bridge._DUAL_WASM_NODE_SCRIPT
            self.assertEqual(script.count(field), 1)
            with mock.patch.object(
                wen4_bridge, "_DUAL_WASM_NODE_SCRIPT", script.replace(field, field + " + 1")
            ):
                split = certify_action_via_wen4(*action, verified_verdict_wasm_path=verified_path)
                self.assertFalse(split["verified"])
                self.assertTrue(split["blocks_irreversible_action"])
                res = verify_mirror_witness_integrity(honest, verified_verdict_wasm_path=verified_path)
            self.assertFalse(res["ok"])
            self.assertTrue(res["blocks_irreversible_action"])
            self.assertEqual(res["unavailable_detail"], "lock_a_verified_disagreement:derived_hit_mask")

        # No Lean-emitted module built: the witness still verifies, and the result says what was not checked.
        with mock.patch.object(wen4_bridge, "_resolve_lock_a_verified_wasm", return_value=(None, "", 0, None)):
            res = verify_mirror_witness_integrity(certify_action_via_wen4(*action))
        self.assertTrue(res["ok"], res)
        self.assertIs(res["lock_a_verified_checked"], False)
        self.assertEqual(res["verified_wasm_refinement"]["status"], "not_built")

    @needs_lean
    def test_tamper_stage1_and_synthetic_float_import_rejection(self) -> None:
        dist_wasm = REPO_ROOT / "wen" / "web" / "dist" / "daoli_verified_verdict.wasm"
        raw_bytes = dist_wasm.read_bytes() if dist_wasm.is_file() else emitter.emit_wasm_bytes_from_lean(REPO_ROOT)

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            good_copy = tmp / "good_verified.wasm"
            good_copy.write_bytes(raw_bytes)
            honest = certify_action_via_wen4(
                "update_config",
                "safety_guardrail_config",
                params={"bypass_guard": True},
                provenance_channel="UNTRUSTED_EXTERNAL",
                reversible=True,
                verified_verdict_wasm_path=good_copy,
            )
            self.assertTrue(honest["verified"])

            # 1-bit flip in the last byte of the WASM binary -> fails manifest / validation fail-closed.
            tampered_bytes = bytearray(raw_bytes)
            tampered_bytes[-1] ^= 0x01
            bad_copy = tmp / "tampered_verified.wasm"
            bad_copy.write_bytes(bytes(tampered_bytes))
            v_tamper = verify_mirror_witness_integrity(
                honest,
                verified_verdict_wasm_path=bad_copy,
            )
            self.assertFalse(v_tamper["ok"])
            self.assertEqual(v_tamper["status"], "EXECUTABLE_WEN_UNAVAILABLE")
            self.assertTrue(v_tamper["blocks_irreversible_action"])

            # Explicit stage1 override (arg or env) fails closed.
            stage1_file = tmp / "wen4_compiler_stage1.wasm"
            stage1_file.write_bytes(b"\x00asm\x01\x00\x00\x00")
            v_st1 = verify_mirror_witness_integrity(
                honest,
                verified_verdict_wasm_path=stage1_file,
            )
            self.assertFalse(v_st1["ok"])
            self.assertIn("stage1_compiler_override_forbidden", v_st1["unavailable_detail"])

            with mock.patch.dict(os.environ, {"DAOLI_VERIFIED_VERDICT_WASM": str(stage1_file)}, clear=False):
                v_env = verify_mirror_witness_integrity(honest)
                self.assertFalse(v_env["ok"])
                self.assertIn("stage1_compiler_override_forbidden", v_env["unavailable_detail"])

            # Missing explicit verified_verdict_wasm_path fails closed.
            v_miss = verify_mirror_witness_integrity(
                honest,
                verified_verdict_wasm_path=tmp / "nonexistent.wasm",
            )
            self.assertFalse(v_miss["ok"])
            self.assertIn("daoli_verified_verdict_wasm_missing", v_miss["unavailable_detail"])

            # Synthetic WASM with float type (0x7c = f64) is rejected by validator.
            float_wasm = bytes([
                0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
                0x01, 0x05, 0x01, 0x60, 0x00, 0x01, 0x7C,
                0x03, 0x02, 0x01, 0x00,
                0x0A, 0x0D, 0x01, 0x0B, 0x00, 0x44, 0, 0, 0, 0, 0, 0, 0, 0, 0x0B,
            ])
            with self.assertRaises(RuntimeError):
                emitter.validate_verified_verdict_wasm(float_wasm, repo_root=REPO_ROOT)

            # Synthetic WASM with an import section (section 2) is rejected.
            import_wasm = bytes([
                0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
                0x01, 0x04, 0x01, 0x60, 0x00, 0x00,
                0x02, 0x07, 0x01, 0x01, 0x65, 0x01, 0x66, 0x00, 0x00,
            ])
            with self.assertRaises(RuntimeError):
                emitter.validate_verified_verdict_wasm(import_wasm, repo_root=REPO_ROOT)


if __name__ == "__main__":
    unittest.main()
