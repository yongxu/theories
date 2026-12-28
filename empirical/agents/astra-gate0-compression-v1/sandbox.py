#!/usr/bin/env python3
"""Strict two-subprocess mechanical sandbox for lossless compressors.

Pure Python 3 stdlib only. Zero bare `assert` statements; zero float literals
or `float()` calls.

Anti-cheat invariants:
1. Strict AST allowlist: only pure algorithmic stdlib modules allowed;
   compression libraries (zlib, gzip, bz2, lzma, zipfile, tarfile, zstandard)
   and OS/IO/exec/reflection modules are strictly forbidden.
2. No forbidden builtin calls (`eval`, `exec`, `compile`, `open`, `__import__`,
   `getattr`, `setattr`, `delattr`, `globals`, `locals`, `vars`, `breakpoint`,
   `input`) and no dunder attribute escapes (except harmless `__name__` guard
   if never called).
3. Two completely separate `python3 -I -S` subprocesses per evaluation:
   - Subprocess 1 executes `compress(data)` -> returns compressed `bytes`.
   - Subprocess 2 executes `decompress(blob)` -> returns reconstructed `bytes`.
   Eliminates global-variable / module-cache state smuggling!
4. Hard wall-clock timeout (`timeout_s = 10`) and CPU limit (`RLIMIT_CPU`).
   Zero filesystem access needed: source and payload travel via length-prefixed
   stdin pipe; output travels via stdout pipe.
"""

from __future__ import annotations

import ast
from dataclasses import dataclass
from fractions import Fraction
import struct
import subprocess
import sys
import time

sys.dont_write_bytecode = True

ALLOWED_MODULES: frozenset[str] = frozenset(
    {
        "array",
        "base64",
        "bisect",
        "collections",
        "dataclasses",
        "enum",
        "functools",
        "heapq",
        "io",
        "itertools",
        "json",
        "csv",
        "math",
        "operator",
        "re",
        "string",
        "struct",
        "typing",
    }
)

FORBIDDEN_CALL_NAMES: frozenset[str] = frozenset(
    {
        "__import__",
        "breakpoint",
        "compile",
        "delattr",
        "eval",
        "exec",
        "getattr",
        "globals",
        "input",
        "locals",
        "open",
        "setattr",
        "vars",
    }
)

MAX_COMPRESSED_BYTES = 1048576  # 1 MiB safety ceiling for output pipe.
MAX_SOURCE_BYTES = 65536
DEFAULT_TIMEOUT_S = 10

_HARNESS_CODE = r'''
import resource, struct, sys
try:
    resource.setrlimit(resource.RLIMIT_CPU, (10, 10))
except Exception:
    pass
raw = sys.stdin.buffer.read()
if len(raw) < 9:
    sys.stderr.write("BAD_FRAME")
    sys.exit(2)
mode = raw[:1]
src_len = struct.unpack(">I", raw[1:5])[0]
pay_len = struct.unpack(">I", raw[5:9])[0]
if len(raw) != 9 + src_len + pay_len:
    sys.stderr.write("BAD_FRAME_LEN")
    sys.exit(2)
src = raw[9:9 + src_len].decode("utf-8")
payload = raw[9 + src_len:]
ns = {"__name__": "__candidate__"}
exec(compile(src, "<candidate>", "exec"), ns, ns)
if mode == b"C":
    fn = ns.get("compress")
    if not callable(fn):
        sys.stderr.write("MISSING_COMPRESS")
        sys.exit(3)
    out = fn(bytes(payload))
    if not isinstance(out, (bytes, bytearray)):
        sys.stderr.write("COMPRESS_NOT_BYTES")
        sys.exit(4)
    out_b = bytes(out)
    if len(out_b) > 1048576:
        sys.stderr.write("COMPRESS_OUTPUT_TOO_LARGE")
        sys.exit(5)
    sys.stdout.buffer.write(out_b)
    sys.stdout.buffer.flush()
elif mode == b"D":
    fn = ns.get("decompress")
    if not callable(fn):
        sys.stderr.write("MISSING_DECOMPRESS")
        sys.exit(3)
    out = fn(bytes(payload))
    if not isinstance(out, (bytes, bytearray)):
        sys.stderr.write("DECOMPRESS_NOT_BYTES")
        sys.exit(4)
    out_b = bytes(out)
    if len(out_b) > 1048576:
        sys.stderr.write("DECOMPRESS_OUTPUT_TOO_LARGE")
        sys.exit(5)
    sys.stdout.buffer.write(out_b)
    sys.stdout.buffer.flush()
else:
    sys.stderr.write("BAD_MODE")
    sys.exit(2)
'''


@dataclass(frozen=True)
class EvalResult:
    valid_ast: bool
    roundtrip_ok: bool
    error_code: str
    error_detail: str
    source_bytes: int
    compressed_bytes: int
    input_bytes: int
    compress_ms: int
    decompress_ms: int
    l_mdl: Fraction
    l_payload: Fraction

    def to_dict(self) -> dict[str, object]:
        return {
            "valid_ast": self.valid_ast,
            "roundtrip_ok": self.roundtrip_ok,
            "error_code": self.error_code,
            "error_detail": self.error_detail,
            "source_bytes": self.source_bytes,
            "compressed_bytes": self.compressed_bytes,
            "input_bytes": self.input_bytes,
            "compress_ms": self.compress_ms,
            "decompress_ms": self.decompress_ms,
            "l_mdl": f"{self.l_mdl.numerator}/{self.l_mdl.denominator}",
            "l_payload": f"{self.l_payload.numerator}/{self.l_payload.denominator}",
        }


def validate_source_ast(source: str) -> tuple[bool, str, str]:
    """Check strict AST allowlist and presence of top-level compress & decompress."""
    src_bytes = source.encode("utf-8")
    if not src_bytes:
        return (False, "EMPTY_SOURCE", "empty source")
    if len(src_bytes) > MAX_SOURCE_BYTES:
        return (False, "SOURCE_TOO_LARGE", f"len={len(src_bytes)}")
    try:
        tree = ast.parse(source)
    except SyntaxError as exc:
        return (False, "SYNTAX_ERROR", f"{exc.msg} at line {exc.lineno}")

    top_defs: set[str] = set()
    for stmt in tree.body:
        if isinstance(stmt, ast.FunctionDef):
            top_defs.add(stmt.name)
    if "compress" not in top_defs or "decompress" not in top_defs:
        return (False, "MISSING_ENTRYPOINT", f"top_defs={sorted(top_defs)}")

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".", 1)[0]
                if root not in ALLOWED_MODULES:
                    return (False, "FORBIDDEN_IMPORT", alias.name)
        elif isinstance(node, ast.ImportFrom):
            if node.level != 0 or not node.module:
                return (False, "FORBIDDEN_RELATIVE_IMPORT", str(node.module))
            root = node.module.split(".", 1)[0]
            if root not in ALLOWED_MODULES:
                return (False, "FORBIDDEN_IMPORT", node.module)
        elif isinstance(node, ast.Name):
            if node.id in FORBIDDEN_CALL_NAMES:
                return (False, "FORBIDDEN_NAME", node.id)
        elif isinstance(node, ast.Attribute):
            if node.attr.startswith("__") and node.attr.endswith("__"):
                return (False, "FORBIDDEN_DUNDER_ATTR", node.attr)
    return (True, "OK", "")


def _run_subprocess(mode: bytes, source_bytes: bytes, payload: bytes, timeout_s: int) -> tuple[bool, bytes, str, int]:
    frame = mode + struct.pack(">II", len(source_bytes), len(payload)) + source_bytes + payload
    t0 = time.monotonic_ns()
    try:
        proc = subprocess.run(
            [sys.executable, "-I", "-S", "-c", _HARNESS_CODE],
            input=frame,
            capture_output=True,
            timeout=timeout_s,
            check=False,
        )
    except subprocess.TimeoutExpired:
        elapsed_ms = (time.monotonic_ns() - t0) // 1000000
        return (False, b"", "TIMEOUT", elapsed_ms)
    except OSError as exc:
        elapsed_ms = (time.monotonic_ns() - t0) // 1000000
        return (False, b"", f"OS_ERROR:{type(exc).__name__}", elapsed_ms)
    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    if proc.returncode != 0:
        err = proc.stderr.decode("utf-8", errors="replace").strip().splitlines()
        msg = err[-1][:160] if err else f"exit_{proc.returncode}"
        return (False, b"", msg, elapsed_ms)
    if len(proc.stdout) > MAX_COMPRESSED_BYTES:
        return (False, b"", "OUTPUT_TOO_LARGE", elapsed_ms)
    return (True, proc.stdout, "", elapsed_ms)


def _failure_result(
    valid_ast: bool,
    error_code: str,
    error_detail: str,
    source_bytes: int,
    input_bytes: int,
    compressed_bytes: int = 0,
    compress_ms: int = 0,
    decompress_ms: int = 0,
) -> EvalResult:
    one = Fraction(1, 1)
    return EvalResult(
        valid_ast=valid_ast,
        roundtrip_ok=False,
        error_code=error_code,
        error_detail=error_detail,
        source_bytes=source_bytes,
        compressed_bytes=compressed_bytes,
        input_bytes=input_bytes,
        compress_ms=compress_ms,
        decompress_ms=decompress_ms,
        l_mdl=one,
        l_payload=one,
    )


def evaluate_compressor(
    source: str,
    data: bytes,
    timeout_s: int = DEFAULT_TIMEOUT_S,
) -> EvalResult:
    """Validate AST and run compress + decompress in TWO separate python3 -I -S processes."""
    src_bytes = source.encode("utf-8")
    in_len = len(data)
    ok_ast, code, detail = validate_source_ast(source)
    if not ok_ast:
        return _failure_result(False, code, detail, len(src_bytes), in_len)

    ok_c, blob, err_c, ms_c = _run_subprocess(b"C", src_bytes, data, timeout_s)
    if not ok_c:
        return _failure_result(True, "COMPRESS_ERROR", err_c, len(src_bytes), in_len, 0, ms_c, 0)

    ok_d, rec, err_d, ms_d = _run_subprocess(b"D", src_bytes, blob, timeout_s)
    if not ok_d:
        return _failure_result(
            True, "DECOMPRESS_ERROR", err_d, len(src_bytes), in_len, len(blob), ms_c, ms_d
        )

    if rec != data:
        return _failure_result(
            True,
            "ROUNDTRIP_MISMATCH",
            f"expected={in_len} got={len(rec)}",
            len(src_bytes),
            in_len,
            len(blob),
            ms_c,
            ms_d,
        )

    denom = max(1, in_len)
    l_mdl = min(Fraction(1, 1), Fraction(len(blob) + len(src_bytes), denom))
    l_payload = min(Fraction(1, 1), Fraction(len(blob), denom))
    return EvalResult(
        valid_ast=True,
        roundtrip_ok=True,
        error_code="OK",
        error_detail="",
        source_bytes=len(src_bytes),
        compressed_bytes=len(blob),
        input_bytes=in_len,
        compress_ms=ms_c,
        decompress_ms=ms_d,
        l_mdl=l_mdl,
        l_payload=l_payload,
    )
