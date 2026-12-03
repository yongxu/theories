"""Single-request, stdlib-only Python binding to the Phase 4 WASM binaries."""

import base64
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess

_RUNNER = Path(__file__).with_name("wasm_bridge_runner.mjs")
_PINNED_NODE = Path("/opt/homebrew/Cellar/node/23.11.0/bin/node")


def _node() -> str:
    if _PINNED_NODE.is_file() and os.access(_PINNED_NODE, os.X_OK):
        return str(_PINNED_NODE)
    node = shutil.which("node")
    if node is None:
        raise RuntimeError("The WASM backend requires Node 23 on PATH.")
    return node


def _decode_report(data: bytes) -> dict:
    try:
        return json.loads(data)
    except RecursionError:
        pass

    # A flat surface expression can elaborate to an AST deeper than the host
    # recursion limit. Keep container nesting on the heap, using the standard
    # JSON decoder for all keys and scalar values (including exact integers).
    source = data.decode("utf-8")
    decoder = json.JSONDecoder()
    pos = 0

    def take(token):
        nonlocal pos
        while pos < len(source) and source[pos] in " \t\r\n":
            pos += 1
        if source.startswith(token, pos):
            pos += len(token)
            return True
        return False

    def require(token):
        if not take(token):
            raise ValueError(f"Expected {token!r} at position {pos} in WASM response")

    def scalar():
        nonlocal pos
        value, pos = decoder.raw_decode(source, pos)
        return value

    require("{")
    root = {}
    pending = [root]
    while pending:
        parent = pending[-1]
        mapping = isinstance(parent, dict)
        if take("}" if mapping else "]"):
            pending.pop()
            continue
        if parent:
            require(",")
        if mapping:
            require('"')
            key, pos = json.decoder.scanstring(source, pos)
            require(":")
        if take("{"):
            value = {}
        elif take("["):
            value = []
        else:
            value = scalar()
        if mapping:
            parent[key] = value
        else:
            parent.append(value)
        if isinstance(value, (list, dict)):
            pending.append(value)
    if source[pos:].strip():
        raise ValueError("Trailing data in WASM response")
    return root


def _invoke(module: str, op: int, payload: bytes) -> dict:
    # Keep all user data opaque to JavaScript, including exact JSON integers.
    request = {"module": module, "op": op, "data": base64.b64encode(payload).decode("ascii")}
    run = subprocess.run([_node(), str(_RUNNER)], input=json.dumps(request).encode(),
                         capture_output=True)
    if run.returncode:
        raise RuntimeError(run.stderr.decode("utf-8", "replace").strip()
                           or f"WASM bridge exited with status {run.returncode}")
    return _decode_report(run.stdout)


def _core(op: int, request: dict) -> dict:
    if not isinstance(request, dict):
        raise TypeError("Expected a JSON object")
    return _invoke("core", op, json.dumps(request, ensure_ascii=False, allow_nan=False,
                                          separators=(",", ":")).encode("utf-8"))


def check_tri_surface(case_dict: dict) -> dict:
    """Elaborate a PRC2 request with its resolved scope object."""
    return _core(1, case_dict)


def run_prc1_envelope(envelope_dict: dict) -> dict:
    """Round-trip a Stage -1 envelope and execute its query."""
    return _core(2, envelope_dict)


def run_prc3_audit(case_dict: dict) -> dict:
    """Return the projection-audit report."""
    return _core(3, case_dict)


def run_fb4_monitor(request_dict: dict) -> dict:
    """Run a pointwise monitor or an exact Rat Ville e-process."""
    return _core(4, request_dict)


def verify_dcert(cert_bytes: bytes, goal_bytes: bytes) -> dict:
    """Return the independent kernel verdict for a caller-supplied goal bundle."""
    frame = b"".join((bytes(16), struct.pack("<I", len(cert_bytes)), cert_bytes,
                      struct.pack("<I", len(goal_bytes)), goal_bytes))
    return _invoke("kernel", 1, frame)


def export_dcert_lean4(cert_bytes: bytes) -> str:
    """Return checked Lean source. A rejected certificate raises ValueError."""
    result = _invoke("kernel", 2, cert_bytes)
    if not result["ok"]:
        raise ValueError(result["code"])
    return result["lean4"]


def compile_wen(source: str, compiler: str = "stage0", profile: str = "mvp") -> bytes:
    """Compile 文 text to executable WASM. A source diagnostic raises ValueError."""
    if compiler not in ("stage0", "stage2") or profile not in ("mvp", "tail-call"):
        raise ValueError("Expected compiler stage0/stage2 and profile mvp/tail-call")
    tail_op = 2 if compiler == "stage0" else 4
    result = _invoke(compiler, 1 if profile == "mvp" else tail_op, source.encode("utf-8"))
    if "error" in result:
        raise ValueError(result["error"]["code"])
    return base64.b64decode(result["wasm"], validate=True)
