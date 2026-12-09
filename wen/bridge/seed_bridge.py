"""Thin stdlib-only Python bridge to `daoli_seed_wasm.wasm` (Ops 0..9).

Pure Python 3.11+ stdlib (`-B -O`-safe: ZERO bare ``assert``, ZERO ``float``
literals, ZERO local home paths, ZERO duplicated solver logic).
"""
from __future__ import annotations

from enum import IntEnum
from fractions import Fraction
import json
import os
from pathlib import Path
import shutil
import subprocess
from typing import Any

DEFAULT_TIMEOUT_SECONDS: int = 30
_PINNED_NODE: Path = Path("/opt/homebrew/Cellar/node/23.11.0/bin/node")
_WEN_ROOT: Path = Path(__file__).resolve().parents[1]
_HOST_MJS: Path = _WEN_ROOT / "runtime" / "daoli_host.mjs"
_DIST_WASM: Path = _WEN_ROOT / "web" / "dist" / "daoli_seed_wasm.wasm"
_TARGET_WASM: Path = (
    _WEN_ROOT / "target" / "wasm32-unknown-unknown" / "release" / "daoli_seed_wasm.wasm"
)
_NODE_SNIPPET: str = (
    "import { readFileSync } from 'node:fs';\n"
    "import { pathToFileURL } from 'node:url';\n"
    "const [hostPath, wasmPath, opStr] = process.argv.slice(1);\n"
    "const { instantiateBufferModule } = await import(pathToFileURL(hostPath).href);\n"
    "const invoke = await instantiateBufferModule(new Uint8Array(readFileSync(wasmPath)), "
    "{ label: 'daoli_seed_wasm', strictExports: false });\n"
    "process.stdout.write(invoke(Number(opStr), new Uint8Array(readFileSync(0))));\n"
)


class SeedBridgeError(RuntimeError):
    """Raised when `daoli_seed_wasm.wasm` invocation or decoding fails."""


class SeedWasmMissingError(SeedBridgeError, FileNotFoundError):
    """Raised when `daoli_seed_wasm.wasm` or `daoli_host.mjs` is absent."""


class SeedOps(IntEnum):
    """Canonical opcode numbers for `daoli_seed_wasm.wasm`."""

    MANIFEST = 0
    EVAL_WEN = 1
    EVAL_DRAFT_BRIDGE = 2
    EVAL_ANALOGY = 4
    EVAL_SEED = 6
    VERIFY_CLEAN_S1 = 7
    STEP_TRACE = 8
    UNFOLD_GLYPH = 9


def resolve_node_bin(node_bin: str | None = None) -> str:
    """Locate pinned Node 23 binary or `node` on PATH."""
    chosen = node_bin or os.environ.get("DAOLI_NODE_BIN")
    if chosen:
        return chosen
    if _PINNED_NODE.is_file() and os.access(_PINNED_NODE, os.X_OK):
        return str(_PINNED_NODE)
    found = shutil.which("node")
    if found is None:
        raise SeedBridgeError("Node 23+ executable is required for seed_bridge")
    return found


def resolve_seed_wasm_path(wasm_path: str | Path | None = None) -> Path:
    """Locate `daoli_seed_wasm.wasm` in dist/ or release target/."""
    explicit = wasm_path if wasm_path is not None else os.environ.get("DAOLI_SEED_WASM")
    if explicit is not None:
        p = Path(explicit)
        if not p.is_file():
            raise SeedWasmMissingError(f"Missing daoli_seed_wasm.wasm at {p}")
        return p
    for candidate in (_DIST_WASM, _TARGET_WASM):
        if candidate.is_file():
            return candidate
    raise SeedWasmMissingError(f"Missing daoli_seed_wasm.wasm (checked {_DIST_WASM} and {_TARGET_WASM})")


def _reject_floats(obj: object, path: str = "$") -> None:
    if isinstance(obj, float):
        raise ValueError(f"COMPILE_ERROR:FLOAT_FORBIDDEN at {path}")
    if isinstance(obj, dict):
        for key, val in obj.items():
            _reject_floats(val, f"{path}.{key}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            _reject_floats(item, f"{path}[{idx}]")


def _reject_nonfinite(token: str) -> Any:
    raise ValueError(f"Non-finite JSON constant rejected: {token!r}")


def encode_payload_no_floats(payload: dict[str, Any] | list[Any] | str | bytes) -> bytes:
    """Encode request payload to UTF-8 bytes after rejecting Python floats."""
    if isinstance(payload, (bytes, bytearray)):
        return bytes(payload)
    if isinstance(payload, str):
        return payload.encode("utf-8")
    _reject_floats(payload)
    return json.dumps(payload, ensure_ascii=False, allow_nan=False, separators=(",", ":")).encode("utf-8")


def decode_response_exact(raw: bytes) -> dict[str, Any]:
    """Decode UTF-8 JSON object without losing exactness or allowing NaN/Inf."""
    text = raw.decode("utf-8")
    if not text.strip():
        raise SeedBridgeError("Empty response from daoli_seed_wasm.wasm")
    parsed = json.loads(text, parse_float=Fraction, parse_constant=_reject_nonfinite)
    if not isinstance(parsed, dict):
        raise SeedBridgeError("Expected JSON object response from daoli_seed_wasm.wasm")
    return parsed


def invoke_seed_op(
    op: int,
    payload: dict[str, Any] | str | bytes = b"",
    *,
    wasm_path: str | Path | None = None,
    node_bin: str | None = None,
    timeout_s: int = DEFAULT_TIMEOUT_SECONDS,
) -> dict[str, Any]:
    """Invoke `daoli_seed_wasm.wasm` via `node --no-maglev` and `daoli_host.mjs`."""
    if isinstance(op, bool) or not isinstance(op, int):
        raise TypeError("op must be an integer")
    if not _HOST_MJS.is_file():
        raise SeedWasmMissingError(f"Missing daoli_host.mjs at {_HOST_MJS}")
    proc = subprocess.run(
        [
            resolve_node_bin(node_bin),
            "--no-maglev",
            "--input-type=module",
            "-e",
            _NODE_SNIPPET,
            str(_HOST_MJS),
            str(resolve_seed_wasm_path(wasm_path)),
            str(int(op)),
        ],
        input=encode_payload_no_floats(payload),
        capture_output=True,
        check=False,
        timeout=timeout_s,
    )
    if proc.returncode != 0:
        err = proc.stderr.decode("utf-8", errors="replace").strip()
        raise SeedBridgeError(f"seed_wasm op={op} failed (rc={proc.returncode}): {err}")
    return decode_response_exact(proc.stdout)


def _call_source(op: int, source_or_payload: str | dict[str, Any], extra: dict[str, Any]) -> dict[str, Any]:
    bridge_opts = {k: extra.pop(k) for k in ("wasm_path", "node_bin", "timeout_s") if k in extra}
    body = {"source": source_or_payload} if isinstance(source_or_payload, str) else dict(source_or_payload)
    body.update(extra)
    return invoke_seed_op(op, body, **bridge_opts)


def manifest(**kwargs: Any) -> dict[str, Any]:
    """Op 0: Fetch engine manifest and capabilities."""
    return invoke_seed_op(SeedOps.MANIFEST, {}, **kwargs)


def eval_wen(source_or_payload: str | dict[str, Any], **opts: Any) -> dict[str, Any]:
    """Op 1: Evaluate deterministic L1 Classical Wen source."""
    return _call_source(SeedOps.EVAL_WEN, source_or_payload, opts)


def eval_draft_bridge(source_or_payload: str | dict[str, Any], **opts: Any) -> dict[str, Any]:
    """Op 2: Evaluate prose draft via non-sovereign S2_UNTRUSTED_SKETCH bridge."""
    if isinstance(source_or_payload, str):
        opts.setdefault("prose", source_or_payload)
    return _call_source(SeedOps.EVAL_DRAFT_BRIDGE, source_or_payload, opts)


def eval_analogy(left_or_payload: str | dict[str, Any], right_source: str | None = None, **opts: Any) -> dict[str, Any]:
    """Op 4: Run role-preserving cross-group analogy transport (`归∘契∘属`)."""
    body = dict(left_or_payload) if isinstance(left_or_payload, dict) else {"source_a": left_or_payload, "source_b": right_source or ""}
    return _call_source(SeedOps.EVAL_ANALOGY, body, opts)


def eval_seed(ir_or_payload: dict[str, Any] | str, **opts: Any) -> dict[str, Any]:
    """Op 6: Evaluate SeedFlowIR directly via Tier 1+2 solver."""
    return _call_source(SeedOps.EVAL_SEED, ir_or_payload, opts)


def verify_clean_s1(source_or_payload: str | dict[str, Any], **opts: Any) -> dict[str, Any]:
    """Op 7: Check clean S1 SealGate admissibility."""
    return _call_source(SeedOps.VERIFY_CLEAN_S1, source_or_payload, opts)


def step_trace(source_or_payload: str | dict[str, Any], **opts: Any) -> dict[str, Any]:
    """Op 8: Produce per-token info-flow microscope trace (`wen-step-trace-v1`)."""
    return _call_source(SeedOps.STEP_TRACE, source_or_payload, opts)


def unfold_glyph(glyph_or_payload: str | dict[str, Any], *, target_rank: int = 0, def_env: dict[str, Any] | None = None, **opts: Any) -> dict[str, Any]:
    """Op 9: Unfold a derived glyph along `operator_order` down to `target_rank`."""
    body = dict(glyph_or_payload) if isinstance(glyph_or_payload, dict) else {"glyph": glyph_or_payload, "target_rank": target_rank}
    if def_env is not None and "def_env" not in body:
        body["def_env"] = def_env
    return _call_source(SeedOps.UNFOLD_GLYPH, body, opts)
