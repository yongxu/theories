"""Unified stdlib-only Python <-> WASM host client for `daoli`.

Pure Python 3.11+ standard library (`-B -O`-safe: zero ``assert``, zero
``float`` literals). Connects Python callers (`daoli/wasm_dispatch.py`,
`daoli-wasm/bridge/wasm_backend.py`, `daoli/semantic_compiler/bridge_cgg.py`)
to `daoli-wasm/runtime/daoli_host.mjs` over:

- A persistent NDJSON stdio Node 23 worker (cached WASM instances, zero
  per-call Node spawn overhead, clean `atexit` shutdown), and
- Single-shot `--batch` (JSON array) / `--single` modes.
"""
from __future__ import annotations

import atexit
import base64
from fractions import Fraction
import json
import os
from pathlib import Path
import selectors
import shutil
import subprocess
import threading
from typing import Any

PINNED_NODE: Path = Path("/opt/homebrew/Cellar/node/23.11.0/bin/node")
DEFAULT_TIMEOUT_SECONDS: int = 120
_SHUTDOWN_WAIT_SECONDS: int = 2
_READ_CHUNK_BYTES: int = 65536


def default_repo_root() -> Path:
    """Return the repository root containing `daoli/` and `daoli-wasm/`."""
    return Path(__file__).resolve().parents[1]


def host_script_path(repo_root: Path | None = None) -> Path:
    """Return `<repo_root>/daoli-wasm/runtime/daoli_host.mjs`."""
    root = Path(repo_root) if repo_root is not None else default_repo_root()
    return root / "daoli-wasm" / "runtime" / "daoli_host.mjs"


def resolve_node_bin(node_bin: str | None = None) -> str:
    """Resolve the pinned Node 23 executable or fall back to `node` on PATH."""
    if node_bin:
        return node_bin
    if PINNED_NODE.is_file() and os.access(PINNED_NODE, os.X_OK):
        return str(PINNED_NODE)
    found = shutil.which("node")
    if found is None:
        raise RuntimeError("The WASM backend requires Node 23 on PATH.")
    return found


def reject_floats(obj: object, path: str = "$") -> None:
    """Raise `ValueError(COMPILE_ERROR:FLOAT_FORBIDDEN)` if any `float` appears."""
    if isinstance(obj, float):
        raise ValueError(f"COMPILE_ERROR:FLOAT_FORBIDDEN: float forbidden at {path}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            reject_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for i, item in enumerate(obj):
            reject_floats(item, f"{path}[{i}]")


def encode_json_no_floats(request: dict[str, Any]) -> bytes:
    """Validate zero `float`s and encode a JSON object deterministically to UTF-8."""
    if not isinstance(request, dict):
        raise TypeError("Expected a JSON object")
    reject_floats(request)
    return json.dumps(
        request,
        ensure_ascii=False,
        allow_nan=False,
        separators=(",", ":"),
    ).encode("utf-8")


def _reject_nonfinite_constant(token: str) -> Any:
    raise ValueError(f"Non-finite JSON constant rejected: {token!r}")


def decode_json_exact(data: bytes, *, parse_float_as_fraction: bool = False) -> Any:
    """Decode UTF-8 JSON with non-finite rejection and deep-nesting heap fallback."""
    text = data.decode("utf-8")
    parse_float = Fraction if parse_float_as_fraction else None
    try:
        return json.loads(
            text,
            parse_float=parse_float,
            parse_constant=_reject_nonfinite_constant,
        )
    except RecursionError:
        pass

    # Iterative heap parser for ASTs deeper than Python's recursion limit.
    decoder = json.JSONDecoder(
        parse_float=parse_float,
        parse_constant=_reject_nonfinite_constant,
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

    def scalar() -> Any:
        nonlocal pos
        skip_ws()
        value, pos = decoder.raw_decode(text, pos)
        return value

    if take("{"):
        root: Any = {}
    elif take("["):
        root = []
    else:
        raise ValueError("Expected JSON object or array in WASM response")

    pending: list[Any] = [root]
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
            value: Any = {}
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


class WasmHostClient:
    """Thread-safe persistent stdio client for `daoli-wasm/runtime/daoli_host.mjs`."""

    def __init__(
        self,
        *,
        repo_root: Path | None = None,
        node_bin: str | None = None,
        default_timeout: int = DEFAULT_TIMEOUT_SECONDS,
    ) -> None:
        self.repo_root: Path = Path(repo_root) if repo_root is not None else default_repo_root()
        self.host_path: Path = host_script_path(self.repo_root)
        self.node_bin_override: str | None = node_bin
        self.default_timeout: int = int(default_timeout)
        self._lock = threading.RLock()
        self._proc: subprocess.Popen[bytes] | None = None
        self._stdout_buf = bytearray()
        self._req_seq: int = 0
        self._closed: bool = False

    def _node(self) -> str:
        return resolve_node_bin(self.node_bin_override)

    def _ensure_host_script(self) -> None:
        if not self.host_path.is_file():
            raise FileNotFoundError(f"daoli_host.mjs not found at {self.host_path}")

    def _spawn(self) -> subprocess.Popen[bytes]:
        self._ensure_host_script()
        node = self._node()
        self._stdout_buf.clear()
        proc = subprocess.Popen(
            [node, str(self.host_path)],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        self._proc = proc
        return proc

    def _kill_proc(self) -> None:
        proc = self._proc
        self._proc = None
        self._stdout_buf.clear()
        if proc is None:
            return
        try:
            if proc.stdin is not None:
                proc.stdin.close()
        except OSError:
            pass
        if proc.poll() is None:
            try:
                proc.wait(timeout=_SHUTDOWN_WAIT_SECONDS)
            except subprocess.TimeoutExpired:
                proc.terminate()
                try:
                    proc.wait(timeout=_SHUTDOWN_WAIT_SECONDS)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()
        for stream in (proc.stdout, proc.stderr):
            if stream is not None:
                try:
                    stream.close()
                except OSError:
                    pass

    def close(self) -> None:
        """Shut down the persistent Node 23 worker cleanly."""
        with self._lock:
            self._closed = True
            self._kill_proc()

    def __enter__(self) -> WasmHostClient:
        return self

    def __exit__(self, *_exc: object) -> None:
        self.close()

    def _read_line(self, proc: subprocess.Popen[bytes], timeout: int) -> bytes:
        stdout = proc.stdout
        if stdout is None:
            raise RuntimeError("WASM host stdout pipe is closed")
        fd = stdout.fileno()
        sel = selectors.DefaultSelector()
        sel.register(fd, selectors.EVENT_READ)
        try:
            while True:
                nl = self._stdout_buf.find(b"\n")
                if nl != -1:
                    line = bytes(self._stdout_buf[:nl])
                    del self._stdout_buf[: nl + 1]
                    return line
                events = sel.select(timeout=timeout)
                if not events:
                    raise TimeoutError(f"WASM host timed out after {timeout}s")
                chunk = os.read(fd, _READ_CHUNK_BYTES)
                if not chunk:
                    stderr_detail = ""
                    if proc.stderr is not None:
                        try:
                            stderr_detail = proc.stderr.read().decode("utf-8", "replace").strip()
                        except OSError:
                            stderr_detail = ""
                    raise RuntimeError(stderr_detail or "WASM host process exited unexpectedly")
                self._stdout_buf.extend(chunk)
        finally:
            sel.close()

    def _send_and_recv_once(self, req_dict: dict[str, Any], timeout: int) -> dict[str, Any]:
        proc = self._proc
        if proc is None or proc.poll() is not None:
            proc = self._spawn()
        if proc.stdin is None:
            raise RuntimeError("WASM host stdin pipe is closed")
        line_out = json.dumps(req_dict, ensure_ascii=False, separators=(",", ":")).encode("utf-8") + b"\n"
        proc.stdin.write(line_out)
        proc.stdin.flush()
        raw_line = self._read_line(proc, timeout)
        parsed = json.loads(raw_line.decode("utf-8"))
        if not isinstance(parsed, dict):
            raise ValueError("WASM host returned non-object response")
        return parsed

    def request(self, payload: dict[str, Any], *, timeout: int | None = None) -> dict[str, Any]:
        """Send one request over the persistent stdio worker (respawns once on broken pipe)."""
        eff_timeout = self.default_timeout if timeout is None else int(timeout)
        with self._lock:
            self._closed = False
            self._req_seq += 1
            req_dict = dict(payload)
            req_dict.setdefault("id", self._req_seq)
            try:
                return self._send_and_recv_once(req_dict, eff_timeout)
            except (BrokenPipeError, OSError, RuntimeError):
                # Recover cleanly if an idle worker died, then retry once.
                self._kill_proc()
                return self._send_and_recv_once(req_dict, eff_timeout)

    def request_batch(
        self,
        requests: list[dict[str, Any]],
        *,
        timeout: int | None = None,
        one_shot: bool = False,
    ) -> list[dict[str, Any]]:
        """Execute a list of requests via single-shot `--batch` or persistent stdio."""
        eff_timeout = self.default_timeout if timeout is None else int(timeout)
        if not one_shot:
            return [self.request(req, timeout=eff_timeout) for req in requests]
        self._ensure_host_script()
        node = self._node()
        body = json.dumps(requests, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
        proc = subprocess.run(
            [node, str(self.host_path), "--batch"],
            input=body,
            capture_output=True,
            timeout=eff_timeout,
        )
        if proc.returncode != 0:
            detail = proc.stderr.decode("utf-8", "replace").strip()
            raise RuntimeError(detail or f"daoli_host --batch exited with status {proc.returncode}")
        parsed = json.loads(proc.stdout.decode("utf-8"))
        if not isinstance(parsed, list):
            raise ValueError("daoli_host --batch returned non-array response")
        return parsed

    def ping(self, *, timeout: int | None = None) -> dict[str, Any]:
        return self.request({"action": "ping"}, timeout=timeout)

    def stats(self, *, timeout: int | None = None) -> dict[str, Any]:
        return self.request({"action": "stats"}, timeout=timeout)

    def _raise_if_error(self, resp: dict[str, Any]) -> None:
        if resp.get("ok"):
            return
        err = resp.get("error")
        if isinstance(err, dict):
            code = str(err.get("code", ""))
            msg = str(err.get("message", "WASM host error"))
        else:
            code = ""
            msg = str(err or "WASM host error")
        if code == "ENOENT":
            raise FileNotFoundError(msg)
        raise RuntimeError(msg)

    def invoke_raw(
        self,
        *,
        module: str | None = None,
        wasm_path: Path | str | None = None,
        op: int = 0,
        payload: bytes = b"",
        timeout: int | None = None,
    ) -> dict[str, Any]:
        """Invoke a module or explicit `.wasm` file and return the raw host envelope."""
        req: dict[str, Any] = {
            "action": "invoke",
            "op": int(op),
            "data": base64.b64encode(payload).decode("ascii"),
        }
        if module is not None:
            req["module"] = module
        if wasm_path is not None:
            resolved = Path(wasm_path)
            if not resolved.is_file():
                raise FileNotFoundError(f"WASM binary not found at {resolved}")
            req["wasm_path"] = str(resolved)
        resp = self.request(req, timeout=timeout)
        self._raise_if_error(resp)
        if resp.get("imports") != 0 or resp.get("zero_floats") is not True:
            raise RuntimeError("WASM host did not confirm 0 imports and 0 floats")
        return resp

    def invoke_module(
        self,
        module: str,
        op: int = 0,
        payload: bytes = b"",
        *,
        timeout: int | None = None,
        parse_float_as_fraction: bool = False,
    ) -> dict[str, Any]:
        """Invoke a named Daoli WASM module and decode its JSON/DCERT/compiled-WASM output."""
        resp = self.invoke_raw(module=module, op=op, payload=payload, timeout=timeout)
        raw_bytes = base64.b64decode(str(resp.get("result_b64", "")), validate=True)
        kind = resp.get("kind")
        if kind == "compiled_wasm":
            return {
                "wasm": base64.b64encode(raw_bytes).decode("ascii"),
                "imports": 0,
                "zero_floats": True,
                "byte_length": len(raw_bytes),
            }
        if kind == "dcert":
            return {
                "ok": True,
                "dcert_b64": base64.b64encode(raw_bytes).decode("ascii"),
            }
        decoded = decode_json_exact(raw_bytes, parse_float_as_fraction=parse_float_as_fraction)
        if not isinstance(decoded, dict):
            raise ValueError(f"WASM module {module!r} returned a non-object JSON value")
        return decoded

    def invoke_wasm_path(
        self,
        wasm_path: Path | str,
        op: int = 0,
        payload: bytes = b"",
        *,
        timeout: int | None = None,
        parse_float_as_fraction: bool = True,
    ) -> dict[str, Any]:
        """Invoke an explicit `.wasm` file (0-import / 0-float enforced) and parse JSON."""
        resp = self.invoke_raw(wasm_path=wasm_path, op=op, payload=payload, timeout=timeout)
        raw_bytes = base64.b64decode(str(resp.get("result_b64", "")), validate=True)
        decoded = decode_json_exact(raw_bytes, parse_float_as_fraction=parse_float_as_fraction)
        if not isinstance(decoded, dict):
            raise ValueError("WASM binary returned a non-object JSON value")
        return decoded

    def execute_wasm_bytes(
        self,
        wasm_bytes: bytes,
        *,
        execute: bool = True,
        op: int = 0,
        runtime_input: bytes | str = b"",
        strict_exports: bool = False,
        timeout: int | None = None,
    ) -> dict[str, Any]:
        """Validate 0-import/0-float/4-export ABI on compiled WASM bytes and optionally run."""
        rt_bytes = runtime_input.encode("utf-8") if isinstance(runtime_input, str) else bytes(runtime_input)
        resp = self.request(
            {
                "action": "exec_bytes",
                "wasm_b64": base64.b64encode(bytes(wasm_bytes)).decode("ascii"),
                "execute": bool(execute),
                "op": int(op),
                "runtime_input_b64": base64.b64encode(rt_bytes).decode("ascii"),
                "strict_exports": bool(strict_exports),
            },
            timeout=timeout,
        )
        self._raise_if_error(resp)
        if resp.get("imports") != 0 or resp.get("zero_floats") is not True:
            raise RuntimeError("WASM host did not confirm 0 imports and 0 floats")
        return resp


_CLIENTS_LOCK = threading.Lock()
_CLIENTS: dict[tuple[str, str], WasmHostClient] = {}


def get_wasm_client(
    *,
    repo_root: Path | None = None,
    node_bin: str | None = None,
    default_timeout: int = DEFAULT_TIMEOUT_SECONDS,
) -> WasmHostClient:
    """Return the cached persistent `WasmHostClient` for `(repo_root, node_bin)`."""
    resolved_root = (Path(repo_root) if repo_root is not None else default_repo_root()).resolve()
    resolved_node = resolve_node_bin(node_bin)
    key = (str(resolved_root), resolved_node)
    with _CLIENTS_LOCK:
        client = _CLIENTS.get(key)
        if client is None:
            client = WasmHostClient(
                repo_root=resolved_root,
                node_bin=resolved_node,
                default_timeout=default_timeout,
            )
            _CLIENTS[key] = client
        return client


def shutdown_all_clients() -> None:
    """Close all persistent `WasmHostClient` Node workers (registered via `atexit`)."""
    with _CLIENTS_LOCK:
        clients = list(_CLIENTS.values())
        _CLIENTS.clear()
    for client in clients:
        try:
            client.close()
        except Exception:
            pass


atexit.register(shutdown_all_clients)


def invoke_module(
    module: str,
    op: int = 0,
    payload: bytes = b"",
    *,
    repo_root: Path | None = None,
    node_bin: str | None = None,
    timeout: int | None = None,
    parse_float_as_fraction: bool = False,
) -> dict[str, Any]:
    """Convenience wrapper over the shared persistent `WasmHostClient`."""
    client = get_wasm_client(repo_root=repo_root, node_bin=node_bin)
    return client.invoke_module(
        module,
        op,
        payload,
        timeout=timeout,
        parse_float_as_fraction=parse_float_as_fraction,
    )


def invoke_wasm_path(
    wasm_path: Path | str,
    op: int = 0,
    payload: bytes = b"",
    *,
    repo_root: Path | None = None,
    node_bin: str | None = None,
    timeout: int | None = None,
    parse_float_as_fraction: bool = True,
) -> dict[str, Any]:
    """Convenience wrapper invoking an explicit `.wasm` file via persistent `WasmHostClient`."""
    resolved = Path(wasm_path)
    if not resolved.is_file():
        raise FileNotFoundError(f"WASM binary not found at {resolved}")
    client = get_wasm_client(repo_root=repo_root, node_bin=node_bin)
    return client.invoke_wasm_path(
        resolved,
        op,
        payload,
        timeout=timeout,
        parse_float_as_fraction=parse_float_as_fraction,
    )


def execute_wasm_bytes(
    wasm_bytes: bytes,
    *,
    execute: bool = True,
    op: int = 0,
    runtime_input: bytes | str = b"",
    strict_exports: bool = False,
    repo_root: Path | None = None,
    node_bin: str | None = None,
    timeout: int | None = None,
) -> dict[str, Any]:
    """Validate and optionally execute compiled WASM bytes via persistent `WasmHostClient`."""
    client = get_wasm_client(repo_root=repo_root, node_bin=node_bin)
    return client.execute_wasm_bytes(
        wasm_bytes,
        execute=execute,
        op=op,
        runtime_input=runtime_input,
        strict_exports=strict_exports,
        timeout=timeout,
    )


__all__ = [
    "DEFAULT_TIMEOUT_SECONDS",
    "PINNED_NODE",
    "WasmHostClient",
    "decode_json_exact",
    "default_repo_root",
    "encode_json_no_floats",
    "execute_wasm_bytes",
    "get_wasm_client",
    "host_script_path",
    "invoke_module",
    "invoke_wasm_path",
    "reject_floats",
    "resolve_node_bin",
    "shutdown_all_clients",
]
