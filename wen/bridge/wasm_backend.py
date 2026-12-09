"""Stdlib-only Python binding to the Phase 4 WASM binaries over `daoli.wasm_client`."""

import base64
from pathlib import Path
import struct
import sys

_REPO_ROOT = Path(__file__).resolve().parents[2]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from daoli import wasm_client as _wasm_client  # noqa: E402

_RUNNER = Path(__file__).with_name("wasm_bridge_runner.mjs")
_PINNED_NODE = _wasm_client.PINNED_NODE


def _node() -> str:
    return _wasm_client.resolve_node_bin()


def _decode_report(data: bytes) -> dict:
    decoded = _wasm_client.decode_json_exact(data, parse_float_as_fraction=False)
    if not isinstance(decoded, dict):
        raise ValueError("Expected JSON object in WASM response")
    return decoded


def _invoke(module: str, op: int, payload: bytes) -> dict:
    # Keep all user data opaque to JavaScript, including exact JSON integers.
    return _wasm_client.invoke_module(module, op, payload, repo_root=_REPO_ROOT)


def _reject_floats(obj: object, path: str = "$") -> None:
    _wasm_client.reject_floats(obj, path)


def _encode_json(request: dict) -> bytes:
    return _wasm_client.encode_json_no_floats(request)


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
