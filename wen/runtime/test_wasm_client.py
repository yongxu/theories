"""Tests for `daoli.wasm_client` persistent host, 0-import/0-float guards, speed, & `-B -O` safety."""
from __future__ import annotations

import ast
import json
from pathlib import Path
import sys
import time
import unittest

_REPO_ROOT = Path(__file__).resolve().parents[2]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from daoli import wasm_client, wasm_dispatch  # noqa: E402
from daoli.semantic_compiler import bridge_cgg  # noqa: E402


def _uleb(n: int) -> list[int]:
    out: list[int] = []
    v = n
    while True:
        b = v & 0x7F
        v >>= 7
        if v:
            b |= 0x80
        out.append(b)
        if not v:
            return out


def _wasm_str(text: str) -> list[int]:
    raw = list(text.encode("utf-8"))
    return _uleb(len(raw)) + raw


def _build_contract_wasm(*, with_wasi_import: bool = False, with_f64_opcode: bool = False) -> bytes:
    types = [
        [0x60, 0x01, 0x7F, 0x01, 0x7F],
        [0x60, 0x00, 0x00],
        [0x60, 0x03, 0x7F, 0x7F, 0x7F, 0x01, 0x7E],
    ]
    type_sec = [len(types), *(b for t in types for b in t)]
    fn_sec = [3, 0, 1, 2]
    mem_sec = [1, 0x00, 1]
    exports = [
        _wasm_str("memory") + [0x02, 0],
        _wasm_str("daoli_alloc") + [0x00, 0],
        _wasm_str("daoli_reset") + [0x00, 1],
        _wasm_str("daoli_invoke") + [0x00, 2],
    ]
    exp_sec = [len(exports), *(b for e in exports for b in e)]
    invoke_body = (
        [0x00, 0x44, 0, 0, 0, 0, 0, 0, 0, 0, 0x1A, 0x42, 0x00, 0x0B]
        if with_f64_opcode
        else [0x00, 0x42, 0x00, 0x0B]
    )
    bodies = [[0x00, 0x41, 0x00, 0x0B], [0x00, 0x0B], invoke_body]
    code_sec = [len(bodies), *(b for body in bodies for b in (_uleb(len(body)) + body))]

    sections: list[tuple[int, list[int]]] = [(1, type_sec)]
    if with_wasi_import:
        imp = [1, *_wasm_str("wasi_snapshot_preview1"), *_wasm_str("fd_write"), 0x00, 0]
        sections.append((2, imp))
    sections.extend([(3, fn_sec), (5, mem_sec), (7, exp_sec), (10, code_sec)])

    out = bytearray([0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00])
    for sec_id, payload in sections:
        out.append(sec_id)
        out.extend(_uleb(len(payload)))
        out.extend(payload)
    return bytes(out)


class WasmClientContractAndSpeedTest(unittest.TestCase):
    def test_ast_zero_assert_and_zero_float_literals(self) -> None:
        owned_py = (
            _REPO_ROOT / "daoli" / "wasm_client.py",
            _REPO_ROOT / "daoli" / "wasm_dispatch.py",
            _REPO_ROOT / "daoli-wasm" / "bridge" / "wasm_backend.py",
            _REPO_ROOT / "daoli" / "semantic_compiler" / "bridge_cgg.py",
            Path(__file__).resolve(),
        )
        for path in owned_py:
            with self.subTest(path=path.name):
                tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
                asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                floats = [
                    n.lineno
                    for n in ast.walk(tree)
                    if isinstance(n, ast.Constant) and isinstance(n.value, float)
                ]
                self.assertEqual(asserts, [], f"assert found in {path.name}: {asserts}")
                self.assertEqual(floats, [], f"float literal found in {path.name}: {floats}")

    def test_rejects_wasi_imports_and_float_opcodes(self) -> None:
        clean_wasm = _build_contract_wasm()
        ok_res = wasm_client.execute_wasm_bytes(clean_wasm, execute=True, op=0, strict_exports=True)
        self.assertTrue(ok_res["ok"])
        self.assertEqual(ok_res["imports"], 0)
        self.assertTrue(ok_res["zero_floats"])

        wasi_wasm = _build_contract_wasm(with_wasi_import=True)
        with self.assertRaisesRegex(RuntimeError, "forbidden imports"):
            wasm_client.execute_wasm_bytes(wasi_wasm, execute=False)

        f64_wasm = _build_contract_wasm(with_f64_opcode=True)
        with self.assertRaisesRegex(RuntimeError, "float opcode 0x44 forbidden"):
            wasm_client.execute_wasm_bytes(f64_wasm, execute=False)

    def test_persistent_stdio_reuse_and_batch_speed(self) -> None:
        with wasm_client.WasmHostClient(repo_root=_REPO_ROOT) as client:
            ping1 = client.ping()
            self.assertTrue(ping1["ok"])
            pid1 = ping1["pid"]

            t0 = time.monotonic_ns()
            for _ in range(157):
                res = client.invoke_module("cgg", 1, '{"surface":"zh","source":"生生"}'.encode("utf-8"))
                self.assertTrue(res["ok"])
                self.assertTrue(res["roundtrip_ok"])
            elapsed_ms = (time.monotonic_ns() - t0) // 1_000_000

            stats = client.stats()
            self.assertEqual(stats["pid"], pid1)
            self.assertEqual(stats["total_calls"], 157)
            self.assertEqual(stats["total_instantiations"], 1)
            self.assertLess(elapsed_ms, 5000, f"157 persistent stdio calls took {elapsed_ms}ms")

            proc = client._proc
        self.assertIsNotNone(proc)
        self.assertIsNotNone(proc.poll(), "WasmHostClient.close() must shut down Node worker cleanly")

    def test_cgg_batch_157_and_dispatch_compat(self) -> None:
        t0 = time.monotonic_ns()
        batch_out = bridge_cgg.invoke_cgg_wasm_batch(
            [(1, {"surface": "zh", "source": "生生"})] * 157,
            one_shot=True,
        )
        elapsed_ms = (time.monotonic_ns() - t0) // 1_000_000
        self.assertEqual(len(batch_out), 157)
        self.assertTrue(all(item["roundtrip_ok"] for item in batch_out))
        self.assertLess(elapsed_ms, 5000, f"157 --batch calls took {elapsed_ms}ms")

        self.assertEqual(bridge_cgg.STATUS_SHAPE_AND_TAINT_CHECKED, "SHAPE_AND_TAINT_CHECKED")
        self.assertEqual(bridge_cgg.STATUS_FINITE_MODEL_PROPERTY_PROVED, "FINITE_MODEL_PROPERTY_PROVED")
        self.assertTrue(hasattr(wasm_dispatch, "_WASM_EXEC_RUNNER"))
        from daoli import unified_wen  # noqa: PLC0415

        self.assertTrue(callable(unified_wen.run_unified_wen_source))

        class _Args:
            target = "fn main() -> i64 { return 42; }"
            compiler = "stage0"
            profile = "mvp"
            no_run = False
            emit_wasm = None
            op = 0
            input_text = ""
            as_json = False

        # Ensure wasm_dispatch.run_wasm_exec_cli uses persistent host cleanly.
        import contextlib
        import io

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = wasm_dispatch.run_wasm_exec_cli(_Args(), _REPO_ROOT)
        self.assertEqual(rc, 0)
        self.assertIn("result=42", buf.getvalue())


if __name__ == "__main__":
    unittest.main()
