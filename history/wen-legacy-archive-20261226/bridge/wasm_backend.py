"""Call the older Wen WASM modules from Python, using only the standard library and Node 23 or later.

Each call starts `wen/runtime/daoli_host.mjs` once, so it is slow and meant for replaying old
results. Only the `kernel` module ships in the repository. `core`, `stage0`, `elab`, `smt` and
`cgg` must be built first (`wen/README.md#legacy-python`). `stage2` is archived, so
`compile_wen(..., compiler="stage2")` raises unless you supply that module yourself.
"""

import base64
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess

_REPO_ROOT = Path(__file__).resolve().parents[2]
_HOST = _REPO_ROOT / "wen/runtime/daoli_host.mjs"
_TIMEOUT_SECONDS = 120


def _node() -> str:
    found = os.environ.get("DAOLI_NODE") or shutil.which("node")
    if not found:
        raise RuntimeError("The WASM backend requires Node 23 or later on PATH (or DAOLI_NODE).")
    return found


def _reject_constant(token: str) -> None:
    raise ValueError(f"Non-finite number in WASM response: {token}")


def _decode_json(data: bytes) -> object:
    """Decode exact JSON, including replies nested deeper than Python's recursion limit."""
    text = data.decode("utf-8")
    try:
        return json.loads(text, parse_constant=_reject_constant)
    except RecursionError:
        pass

    # Iterative heap parser for ASTs deeper than Python's recursion limit.
    decoder = json.JSONDecoder(
        parse_constant=_reject_constant,
    )
    pos = 0
    length = len(text)

    def skip_ws() -> None:
        nonlocal pos
        while pos < length and text[pos] in " \t\r\n":
            pos += 1

    def take(token: str) -> bool:
        nonlocal pos
        skip_ws()
        if text.startswith(token, pos):
            pos += len(token)
            return True
        return False

    def require(token: str) -> None:
        if not take(token):
            raise ValueError(f"Expected {token!r} at position {pos} in WASM response")

    def scalar() -> object:
        nonlocal pos
        skip_ws()
        value, pos = decoder.raw_decode(text, pos)
        return value

    if take("{"):
        root: list | dict = {}
    elif take("["):
        root = []
    else:
        raise ValueError("Expected JSON object or array in WASM response")

    pending: list = [root]
    while pending:
        parent = pending[-1]
        mapping = isinstance(parent, dict)
        if take("}" if mapping else "]"):
            pending.pop()
            continue
        if parent:
            require(",")
        key = ""
        if mapping:
            require('"')
            key, pos = json.decoder.scanstring(text, pos)
            require(":")
        if take("{"):
            value: object = {}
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
    if text[pos:].strip():
        raise ValueError("Trailing data in WASM response")
    return root


def _decode_report(data: bytes) -> dict:
    decoded = _decode_json(data)
    if not isinstance(decoded, dict):
        raise ValueError("Expected JSON object in WASM response")
    return decoded


def _invoke(module: str, op: int, payload: bytes) -> dict:
    # Keep all user data opaque to JavaScript, including exact JSON integers.
    request = {"action": "invoke", "module": module, "op": op,
               "data": base64.b64encode(payload).decode("ascii")}
    run = subprocess.run([_node(), "--no-maglev", str(_HOST), "--single"],
                         input=json.dumps(request).encode("ascii"), capture_output=True,
                         timeout=_TIMEOUT_SECONDS, cwd=_REPO_ROOT, check=False)
    if not run.stdout.strip():
        raise RuntimeError(run.stderr.decode("utf-8", "replace").strip() or "WASM host gave no reply")
    reply = _decode_report(run.stdout)
    if not reply.get("ok"):
        raise RuntimeError((reply.get("error") or {}).get("message") or "WASM invocation failed")
    encoded = reply["result_b64"]
    if reply["kind"] == "compiled_wasm":
        return {"wasm": encoded}
    if reply["kind"] == "dcert":
        return {"ok": True, "dcert_b64": encoded}
    return _decode_report(base64.b64decode(encoded, validate=True))


def _reject_floats(obj: object, path: str = "$") -> None:
    if isinstance(obj, float):
        raise ValueError(f"COMPILE_ERROR:FLOAT_FORBIDDEN: float forbidden at {path}")
    if isinstance(obj, dict):
        for key, value in obj.items():
            _reject_floats(value, f"{path}.{key}")
    elif isinstance(obj, (list, tuple)):
        for index, item in enumerate(obj):
            _reject_floats(item, f"{path}[{index}]")


def _encode_json(request: dict) -> bytes:
    if not isinstance(request, dict):
        raise TypeError("Expected a JSON object")
    _reject_floats(request)
    return json.dumps(request, ensure_ascii=False, allow_nan=False,
                      separators=(",", ":")).encode("utf-8")


def _core(op: int, request: dict) -> dict:
    return _invoke("core", op, _encode_json(request))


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


def run_elab(
    request: dict | str | bytes = b"",
    op: int = 1,
    *,
    export_lean4: bool = True,
    goal_dcert: bytes | None = None,
) -> dict:
    """Invoke `daoli-elab` WASM (op 1 compile+verify, 2 dcert, 3 wall suite, 4 info, 5 goal frame, 6 CGG Op 8 hooks)."""
    if op in (1, 2):
        if isinstance(request, str):
            body: dict = {"source": request}
            if op == 1:
                body["export_lean4"] = bool(export_lean4)
            if goal_dcert is not None:
                body["goal_dcert"] = list(goal_dcert)
            payload = _encode_json(body)
        elif isinstance(request, dict):
            body = dict(request)
            if op == 1 and "source" in body and "export_lean4" not in body:
                body["export_lean4"] = bool(export_lean4)
            payload = _encode_json(body)
        elif isinstance(request, (bytes, bytearray)):
            payload = bytes(request)
        else:
            raise TypeError("Expected dict, str, or bytes for run_elab")
    elif op in (3, 6):
        if request == b"" or request is None:
            payload = _encode_json({"export_lean4": bool(export_lean4)})
        elif isinstance(request, dict):
            body = dict(request)
            if "export_lean4" not in body:
                body["export_lean4"] = bool(export_lean4)
            payload = _encode_json(body)
        else:
            raise TypeError("Expected dict or empty request for run_elab op 3/6")
    elif op == 4:
        payload = b""
    elif op == 5:
        if isinstance(request, (bytes, bytearray)):
            payload = bytes(request)
        elif isinstance(request, str) and goal_dcert is not None:
            payload = struct.pack("<I", len(goal_dcert)) + goal_dcert + request.encode("utf-8")
        else:
            raise TypeError("run_elab op 5 requires raw binary frame bytes or (source str + goal_dcert)")
    else:
        payload = _encode_json(request) if isinstance(request, dict) else bytes(request)

    result = _invoke("elab", op, payload)
    if op == 2 and isinstance(result, dict) and "dcert_b64" in result:
        result["dcert"] = base64.b64decode(result["dcert_b64"], validate=True)
    return result


def run_smt_audit(request_dict: dict | None = None, *, op: int = 1) -> dict:
    """Invoke `daoli-smt` WASM (op 1 unbounded PRC3 audit, 2 QF_LRA+Bool+EUF solver, 3 info)."""
    if op == 3 and request_dict is None:
        payload = b""
    else:
        payload = _encode_json({} if request_dict is None else request_dict)
    return _invoke("smt", op, payload)


def run_cgg(
    op_or_request: int | dict,
    request_dict: dict | None = None,
    *,
    op: int | None = None,
) -> dict:
    """Invoke `daoli-cgg` WASM (Ops 1..8, e.g. `run_cgg(8)` or `run_cgg(1, {...})`)."""
    if isinstance(op_or_request, dict):
        resolved_op = 1 if op is None else op
        payload_dict = op_or_request
    elif isinstance(op_or_request, int) and not isinstance(op_or_request, bool):
        resolved_op = op_or_request
        payload_dict = {} if request_dict is None else request_dict
    else:
        raise TypeError("Expected op (int) or request (dict)")
    return _invoke("cgg", resolved_op, _encode_json(payload_dict))
