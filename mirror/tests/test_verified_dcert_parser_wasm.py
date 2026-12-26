"""Unit tests for Lean-compiled `daoli_verified_dcert_parser.wasm` (Tier A4).

Pure Python 3 stdlib only.
ZERO bare `assert`, ZERO floating-point literals or identifiers, ZERO semicolons,
line width <= 100 chars, zero hardcoded host paths.
"""
from __future__ import annotations

import ast
import io
import json
from pathlib import Path
import sys
import tempfile
import tokenize
import unittest

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(REPO_ROOT / "wen" / "scripts") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "wen" / "scripts"))

import emit_verified_dcert_parser_wasm as emitter  # noqa: E402
import verify_verified_dcert_parser_wasm as verifier  # noqa: E402
from mirror.tests.needs_lean import needs_lean  # noqa: E402


def _ensure_wasm_path(tmp: Path) -> Path:
    dist_wasm = REPO_ROOT / emitter.DEFAULT_WASM_REL
    if dist_wasm.is_file():
        return dist_wasm
    out = tmp / "daoli_verified_dcert_parser.wasm"
    out.write_bytes(emitter.emit_wasm_bytes_from_lean(REPO_ROOT))
    return out


class VerifiedDcertParserWasmTests(unittest.TestCase):
    def test_ast_hygiene_zero_asserts_zero_floats_zero_semis_and_width(self) -> None:
        float_id = "fl" + "oat"
        targets = (
            REPO_ROOT / "wen" / "scripts" / "emit_verified_dcert_parser_wasm.py",
            REPO_ROOT / "wen" / "scripts" / "verify_verified_dcert_parser_wasm.py",
            Path(__file__).resolve(),
        )
        for path in targets:
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            bare_asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            float_lits = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and type(n.value).__name__ == float_id
            ]
            float_names = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Name) and n.id == float_id
            ]
            semis = [
                tok.start[0]
                for tok in tokenize.generate_tokens(io.StringIO(src).readline)
                if tok.type == tokenize.OP and tok.string == ";"
            ]
            long_lines = [
                (idx, len(line))
                for idx, line in enumerate(src.splitlines(), start=1)
                if len(line) > 100
            ]
            self.assertEqual(bare_asserts, [], str(path))
            self.assertEqual(float_lits, [], str(path))
            self.assertEqual(float_names, [], str(path))
            self.assertEqual(semis, [], str(path))
            self.assertEqual(long_lines, [], str(path))
            self.assertNotIn("/Us" + "ers/", src, str(path))
            self.assertNotIn("/ho" + "me/", src, str(path))

    def test_manifest_schema_and_optional_on_disk_wasm_validation(self) -> None:
        manifest_path = REPO_ROOT / emitter.DEFAULT_MANIFEST_REL
        wasm_path = REPO_ROOT / emitter.DEFAULT_WASM_REL
        self.assertTrue(manifest_path.is_file(), "Missing verified dcert parser manifest")

        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        self.assertEqual(manifest["schema"], emitter.MANIFEST_SCHEMA)
        self.assertEqual(manifest["lean_module"], "Dao.Alignment.Runtime.DcertWasmParser")
        self.assertEqual(manifest["lean_export"], "dcertParserWasmBytes")
        self.assertEqual(manifest["memory_pages"], 1)
        self.assertEqual(manifest["memory_bytes"], 65536)
        self.assertTrue(manifest["zero_imports"])
        self.assertTrue(manifest["zero_floats"])
        self.assertTrue(manifest["webassembly_validate"])
        self.assertEqual(len(manifest.get("exports") or []), 9)

        if wasm_path.is_file():
            info = emitter.check_verified_dcert_parser_wasm_manifest(
                repo_root=REPO_ROOT,
                check_lean_repro=False,
            )
            self.assertTrue(info["ok"])
            self.assertTrue(info["disk_wasm_checked"])
            self.assertEqual(info["exports_count"], 9)

    def test_tampered_wasm_rejected_by_manifest_check(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            tampered = Path(tmpdir) / "tampered.wasm"
            tampered.write_bytes(b"\x00asm\x01\x00\x00\x00bad")
            with self.assertRaises(RuntimeError):
                emitter.check_verified_dcert_parser_wasm_manifest(
                    repo_root=REPO_ROOT,
                    wasm_path=tampered,
                    check_lean_repro=False,
                )

    @needs_lean
    def test_lean_reproducibility_and_three_way_differential_parity(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            wasm_path = _ensure_wasm_path(Path(tmpdir))
            repro = emitter.check_verified_dcert_parser_wasm_manifest(
                repo_root=REPO_ROOT,
                wasm_path=wasm_path,
                check_lean_repro=True,
            )
            self.assertTrue(repro["ok"])
            self.assertTrue(repro["disk_wasm_checked"])
            self.assertTrue(repro["lean_repro_checked"])

            report = verifier.run_differential_verification(
                wasm_path=wasm_path,
                run_lean=True,
            )
            self.assertTrue(report["ok"], json.dumps(report["mismatches"], indent=2))
            self.assertEqual(report["mismatches"], [])
            self.assertEqual(
                report["engines"],
                ["node_v8_wasm", "lean_parseDcertSpec", "python_independent_decoder"],
            )
            # 23 fixtures * 2 offsets + 3 synthetic valid = 49 accepted; 25 negative rejected
            self.assertGreaterEqual(report["accepted_cases"], 49)
            self.assertGreaterEqual(report["rejected_cases"], 25)
            self.assertGreaterEqual(report["bounds_probes_checked"], 6)


if __name__ == "__main__":
    unittest.main()
