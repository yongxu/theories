"""Stdlib-only Python bridge to `daoli_seed_wasm.wasm` (`04c` Ops 0..9 + `05` Live Ops 10..15).

Pure Python 3.11+ stdlib (`-B -O`-safe: ZERO bare ``assert``, ZERO ``float``
literals, ZERO local home paths, ZERO fixed-bit bitmap truncation, ZERO
duplicated solver logic).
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

CANON_VERSION_05: str = "05-wen4-first-principles"
FOUR_ORTHOGONAL_ACCOUNTS: tuple[str, ...] = ("ΔΦ", "Δ信", "Δ变", "Δ子")
STATE_ROOTS_10: tuple[str, ...] = (
    "EnvRoot",
    "WindowRoot",
    "ClaimRoot",
    "CausalRoot",
    "ScaleRoot",
    "AtlasRoot",
    "StochRoot",
    "TaintRoot",
    "GoalRoot",
    "LedgerRoot",
)
INFO_POLARITIES_7: tuple[str, ...] = ("≡", "▼", "▲", "⊕", "⋈", "⚡", "◇")
_FORBIDDEN_BITMAP_KEYS: frozenset[str] = frozenset({
    "w4tr_u16",
    "w4tr_bytes",
    "w4tr_hex",
    "w4tr_bitmap",
    "packed_u16_delta",
})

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
    "const hostUrl = hostPath.startsWith('file://') ? hostPath : pathToFileURL(hostPath).href;\n"
    "const { instantiateBufferModule } = await import(hostUrl);\n"
    "const invoke = await instantiateBufferModule(new Uint8Array(readFileSync(wasmPath)), "
    "{ label: 'daoli_seed_wasm', strictExports: false });\n"
    "process.stdout.write(invoke(Number(opStr), new Uint8Array(readFileSync(0))));\n"
)

_NODE_BATCH_SNIPPET: str = (
    "import { readFileSync } from 'node:fs';\n"
    "import { pathToFileURL } from 'node:url';\n"
    "const [hostPath, wasmPath] = process.argv.slice(1);\n"
    "const hostUrl = hostPath.startsWith('file://') ? hostPath : pathToFileURL(hostPath).href;\n"
    "const { instantiateBufferModule } = await import(hostUrl);\n"
    "const invoke = await instantiateBufferModule(new Uint8Array(readFileSync(wasmPath)), "
    "{ label: 'daoli_seed_wasm', strictExports: false });\n"
    "const batch = JSON.parse(readFileSync(0, 'utf8'));\n"
    "const out = batch.map((it) => Buffer.from(invoke(Number(it.op), String(it.payload_json))).toString('utf8'));\n"
    "process.stdout.write(JSON.stringify(out));\n"
)

_NODE_STREAM_SERVER_SNIPPET: str = (
    "import { readFileSync } from 'node:fs';\n"
    "import { createInterface } from 'node:readline';\n"
    "import { pathToFileURL } from 'node:url';\n"
    "const [hostPath, wasmPath] = process.argv.slice(1);\n"
    "const hostUrl = hostPath.startsWith('file://') ? hostPath : pathToFileURL(hostPath).href;\n"
    "const { instantiateBufferModule } = await import(hostUrl);\n"
    "const invoke = await instantiateBufferModule(new Uint8Array(readFileSync(wasmPath)), "
    "{ label: 'daoli_seed_wasm', strictExports: false });\n"
    "const rl = createInterface({ input: process.stdin, crlfDelay: Infinity });\n"
    "for await (const line of rl) {\n"
    "  const trimmed = line.trim();\n"
    "  if (!trimmed) continue;\n"
    "  const req = JSON.parse(trimmed);\n"
    "  const raw = Buffer.from(invoke(Number(req.op), String(req.payload_json))).toString('utf8');\n"
    "  process.stdout.write(JSON.stringify({ ok: true, raw }) + '\\n');\n"
    "}\n"
)


class SeedBridgeError(RuntimeError):
    """Raised when `daoli_seed_wasm.wasm` invocation or decoding fails."""


class SeedWasmMissingError(SeedBridgeError, FileNotFoundError):
    """Raised when `daoli_seed_wasm.wasm` or `daoli_host.mjs` is absent."""


class SeedOps(IntEnum):
    """Canonical opcode numbers for `daoli_seed_wasm.wasm` (`04c` + `05` live stream)."""

    MANIFEST = 0
    EVAL_WEN = 1
    EVAL_DRAFT_BRIDGE = 2
    EVAL_ANALOGY = 4
    EVAL_SEED = 6
    VERIFY_CLEAN_S1 = 7
    STEP_TRACE = 8
    UNFOLD_GLYPH = 9
    SESSION_UPDATE_TEXT = 10
    INSPECT_GLYPH_STEP = 11
    SCRUB_TURING_TICK = 12
    STEP_TURING_QUANTUM = 13
    DIFF_ARBITRARY_STEPS = 14
    SESSION_STATS_AND_GC = 15
    F7_CALCULUS_EVAL = 16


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
    raise SeedWasmMissingError(
        f"Missing daoli_seed_wasm.wasm (checked {_DIST_WASM} and {_TARGET_WASM})"
    )


def _reject_floats(obj: object, path: str = "$") -> None:
    if isinstance(obj, float):
        raise ValueError(f"COMPILE_ERROR:FLOAT_FORBIDDEN at {path}")
    if isinstance(obj, dict):
        for key, val in obj.items():
            if isinstance(key, float):
                raise ValueError(f"COMPILE_ERROR:FLOAT_FORBIDDEN at {path}")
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
    return json.dumps(
        payload,
        ensure_ascii=False,
        allow_nan=False,
        separators=(",", ":"),
    ).encode("utf-8")


def decode_response_exact(raw: bytes | str) -> dict[str, Any]:
    """Decode UTF-8 JSON object without losing exactness or allowing NaN/Inf."""
    text = raw.decode("utf-8") if isinstance(raw, (bytes, bytearray)) else raw
    if not text.strip():
        raise SeedBridgeError("Empty response from daoli_seed_wasm.wasm")
    parsed = json.loads(text, parse_float=Fraction, parse_constant=_reject_nonfinite)
    if not isinstance(parsed, dict):
        raise SeedBridgeError("Expected JSON object response from daoli_seed_wasm.wasm")
    return parsed


def extract_full_glyph_accounts(delta_frame: dict[str, Any]) -> dict[str, dict[str, Any]]:
    """Validate and normalize a `FullGlyphDelta` into its four orthogonal accounts.

    Rejects any fixed-bit `W4TR` `u16` bitmap truncation or float values.
    """
    if not isinstance(delta_frame, dict):
        raise SeedBridgeError("FullGlyphDelta frame must be a JSON object")
    _reject_floats(delta_frame)
    if any(k in delta_frame for k in _FORBIDDEN_BITMAP_KEYS):
        raise SeedBridgeError("Fixed-bit W4TR bitmap compression forbidden in FullGlyphDelta")
    src = (
        delta_frame["full_glyph_delta"]
        if isinstance(delta_frame.get("full_glyph_delta"), dict)
        else (delta_frame["frame"] if isinstance(delta_frame.get("frame"), dict) else delta_frame)
    )
    if any(k in src for k in _FORBIDDEN_BITMAP_KEYS):
        raise SeedBridgeError("Fixed-bit W4TR bitmap compression forbidden in FullGlyphDelta")
    acc = src.get("accounts") if isinstance(src.get("accounts"), dict) else src
    mapping = (
        ("ΔΦ", ("delta_phi",)),
        ("Δ信", ("delta_info", "delta_xin")),
        ("Δ变", ("delta_change", "delta_bian")),
        ("Δ子", ("delta_zi",)),
    )
    out: dict[str, dict[str, Any]] = {}
    for zh_key, ascii_keys in mapping:
        val = acc.get(zh_key)
        if val is None:
            for ak in ascii_keys:
                if ak in src:
                    val = src[ak]
                    break
        if not isinstance(val, dict):
            raise SeedBridgeError(
                f"FullGlyphDelta missing structured account {zh_key} ({'/'.join(ascii_keys)})"
            )
        if any(k in val for k in _FORBIDDEN_BITMAP_KEYS):
            raise SeedBridgeError(f"Fixed-bit bitmap key forbidden inside account {zh_key}")
        out[zh_key] = val
    return out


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
            _HOST_MJS.as_uri(),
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


def invoke_seed_batch(
    calls: list[tuple[int, dict[str, Any] | str]],
    *,
    wasm_path: str | Path | None = None,
    node_bin: str | None = None,
    timeout_s: int = DEFAULT_TIMEOUT_SECONDS,
) -> list[dict[str, Any]]:
    """Execute multiple `(op, payload)` calls sequentially inside ONE WASM instance.

    Preserves stateful `SessionSlab` across `Ops 10..15` while keeping exact
    zero-float JSON encoding/decoding on every frame.
    """
    if not isinstance(calls, list) or not calls:
        raise ValueError("calls must be a non-empty list of (op, payload) pairs")
    if not _HOST_MJS.is_file():
        raise SeedWasmMissingError(f"Missing daoli_host.mjs at {_HOST_MJS}")
    wire_items: list[dict[str, Any]] = []
    for idx, item in enumerate(calls):
        if not isinstance(item, (tuple, list)) or len(item) != 2:
            raise TypeError(f"calls[{idx}] must be an (op, payload) 2-tuple")
        op, body = item
        if isinstance(op, bool) or not isinstance(op, int):
            raise TypeError(f"calls[{idx}] op must be an integer")
        payload_json = encode_payload_no_floats(body).decode("utf-8")
        wire_items.append({"op": int(op), "payload_json": payload_json})

    proc = subprocess.run(
        [
            resolve_node_bin(node_bin),
            "--no-maglev",
            "--input-type=module",
            "-e",
            _NODE_BATCH_SNIPPET,
            _HOST_MJS.as_uri(),
            str(resolve_seed_wasm_path(wasm_path)),
        ],
        input=encode_payload_no_floats(wire_items),
        capture_output=True,
        check=False,
        timeout=timeout_s,
    )
    if proc.returncode != 0:
        err = proc.stderr.decode("utf-8", errors="replace").strip()
        raise SeedBridgeError(f"seed_wasm batch failed (rc={proc.returncode}): {err}")
    raw_text = proc.stdout.decode("utf-8")
    if not raw_text.strip():
        raise SeedBridgeError("Empty batch response from daoli_seed_wasm.wasm")
    raw_lines = json.loads(raw_text, parse_constant=_reject_nonfinite)
    if not isinstance(raw_lines, list) or len(raw_lines) != len(calls):
        raise SeedBridgeError("Malformed batch response array from daoli_seed_wasm.wasm")
    return [decode_response_exact(str(line)) for line in raw_lines]


def _extract_bridge_opts(extra: dict[str, Any]) -> dict[str, Any]:
    return {k: extra.pop(k) for k in ("wasm_path", "node_bin", "timeout_s") if k in extra}


def _call_source(op: int, source_or_payload: str | dict[str, Any], extra: dict[str, Any]) -> dict[str, Any]:
    bridge_opts = _extract_bridge_opts(extra)
    body = {"source": source_or_payload} if isinstance(source_or_payload, str) else dict(source_or_payload)
    body.update(extra)
    return invoke_seed_op(op, body, **bridge_opts)


# ============================================================================
# Legacy & Core Stateless Operations (Ops 0, 1, 2, 4, 6, 7, 8, 9)
# ============================================================================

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
    body = (
        dict(left_or_payload)
        if isinstance(left_or_payload, dict)
        else {"source_a": left_or_payload, "source_b": right_source or ""}
    )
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


def unfold_glyph(
    glyph_or_payload: str | dict[str, Any],
    *,
    target_rank: int = 0,
    def_env: dict[str, Any] | None = None,
    **opts: Any,
) -> dict[str, Any]:
    """Op 9: Unfold a derived glyph along `operator_order` down to `target_rank`."""
    body = (
        dict(glyph_or_payload)
        if isinstance(glyph_or_payload, dict)
        else {"glyph": glyph_or_payload, "target_rank": target_rank}
    )
    if def_env is not None and "def_env" not in body:
        body["def_env"] = def_env
    return _call_source(SeedOps.UNFOLD_GLYPH, body, opts)


# ============================================================================
# Wen 4.0 (`05-wen4-first-principles`) Live Info-Flow & FullGlyphDelta APIs
# ============================================================================

def _build_session_update_body(
    source_or_payload: str | dict[str, Any],
    *,
    session_id: str = "default",
    edit_byte_offset: int | None = None,
    fuel_quantum: int | None = None,
    canon: str = CANON_VERSION_05,
    extra: dict[str, Any] | None = None,
) -> dict[str, Any]:
    if isinstance(source_or_payload, str):
        body: dict[str, Any] = {
            "session_id": session_id,
            "text": source_or_payload,
            "source": source_or_payload,
            "canon": canon,
        }
    else:
        body = dict(source_or_payload)
        body.setdefault("session_id", session_id)
        body.setdefault("canon", canon)
        if "source" in body and "text" not in body:
            body["text"] = body["source"]
        elif "text" in body and "source" not in body:
            body["source"] = body["text"]
    if edit_byte_offset is not None:
        if isinstance(edit_byte_offset, bool) or not isinstance(edit_byte_offset, int) or edit_byte_offset < 0:
            raise ValueError("edit_byte_offset must be a non-negative int")
        body["edit_byte_offset"] = edit_byte_offset
    if fuel_quantum is not None:
        if isinstance(fuel_quantum, bool) or not isinstance(fuel_quantum, int) or fuel_quantum <= 0:
            raise ValueError("fuel_quantum must be a positive int")
        body["fuel_quantum"] = fuel_quantum
    if extra:
        body.update(extra)
    return body


def _build_inspect_glyph_body(
    step_idx_or_payload: int | dict[str, Any],
    *,
    session_id: str = "default",
    zoom_level: str = "macro",
    include_neighbors: int = 0,
    extra: dict[str, Any] | None = None,
) -> dict[str, Any]:
    if zoom_level not in ("macro", "atomic"):
        raise ValueError(f"zoom_level must be 'macro' or 'atomic', got {zoom_level!r}")
    if isinstance(include_neighbors, bool) or not isinstance(include_neighbors, int) or include_neighbors < 0:
        raise ValueError("include_neighbors must be a non-negative int")
    if isinstance(step_idx_or_payload, dict):
        body = dict(step_idx_or_payload)
        body.setdefault("session_id", session_id)
        body.setdefault("zoom_level", zoom_level)
        body.setdefault("include_neighbors", include_neighbors)
        if "glyph_idx" in body and "step_idx" not in body:
            body["step_idx"] = body["glyph_idx"]
        elif "step_idx" in body and "glyph_idx" not in body:
            body["glyph_idx"] = body["step_idx"]
    else:
        if isinstance(step_idx_or_payload, bool) or not isinstance(step_idx_or_payload, int) or step_idx_or_payload < 0:
            raise ValueError("step_idx must be a non-negative int")
        body = {
            "session_id": session_id,
            "step_idx": step_idx_or_payload,
            "glyph_idx": step_idx_or_payload,
            "zoom_level": zoom_level,
            "include_neighbors": include_neighbors,
        }
    if extra:
        body.update(extra)
    return body


def session_update_text(
    source_or_payload: str | dict[str, Any],
    *,
    session_id: str = "default",
    edit_byte_offset: int | None = None,
    fuel_quantum: int | None = None,
    canon: str = CANON_VERSION_05,
    **opts: Any,
) -> dict[str, Any]:
    """Op 10: Update `SessionSlab` Wen 4.0 (`05`) text and capture live glyph stream."""
    bridge_opts = _extract_bridge_opts(opts)
    body = _build_session_update_body(
        source_or_payload,
        session_id=session_id,
        edit_byte_offset=edit_byte_offset,
        fuel_quantum=fuel_quantum,
        canon=canon,
        extra=opts,
    )
    return invoke_seed_op(SeedOps.SESSION_UPDATE_TEXT, body, **bridge_opts)


def inspect_glyph_step(
    step_idx_or_payload: int | dict[str, Any],
    *,
    session_id: str = "default",
    zoom_level: str = "macro",
    include_neighbors: int = 0,
    **opts: Any,
) -> dict[str, Any]:
    """Op 11: Query structured `FullGlyphDelta` (`ΔΦ · Δ信 · Δ变 · Δ子`) & `ZoomSpan` at `step_idx`."""
    bridge_opts = _extract_bridge_opts(opts)
    body = _build_inspect_glyph_body(
        step_idx_or_payload,
        session_id=session_id,
        zoom_level=zoom_level,
        include_neighbors=include_neighbors,
        extra=opts,
    )
    return invoke_seed_op(SeedOps.INSPECT_GLYPH_STEP, body, **bridge_opts)


def scrub_turing_tick(
    target_tick_or_payload: int | dict[str, Any],
    *,
    session_id: str = "default",
    exec_session_id: str | None = None,
    exec_name: str | None = None,
    window_radius: int = 64,
    **opts: Any,
) -> dict[str, Any]:
    """Op 12: Time-travel scrub to `target_tick` of a `立运曰` execution loop via log checkpoints."""
    bridge_opts = _extract_bridge_opts(opts)
    chosen_exec = exec_name if exec_name is not None else exec_session_id
    if isinstance(target_tick_or_payload, dict):
        body = dict(target_tick_or_payload)
        body.setdefault("session_id", session_id)
        body.setdefault("window_radius", window_radius)
        if chosen_exec is not None:
            body.setdefault("exec_name", chosen_exec)
            body.setdefault("exec_session_id", chosen_exec)
    else:
        if isinstance(target_tick_or_payload, bool) or not isinstance(target_tick_or_payload, int) or target_tick_or_payload < 0:
            raise ValueError("target_tick must be a non-negative int")
        body = {
            "session_id": session_id,
            "target_tick": target_tick_or_payload,
            "window_radius": window_radius,
        }
        if chosen_exec is not None:
            body["exec_name"] = chosen_exec
            body["exec_session_id"] = chosen_exec
    body.update(opts)
    return invoke_seed_op(SeedOps.SCRUB_TURING_TICK, body, **bridge_opts)


def step_turing_quantum(
    fuel_steps_or_payload: int | dict[str, Any] = 16384,
    *,
    session_id: str = "default",
    exec_session_id: str | None = None,
    exec_name: str | None = None,
    **opts: Any,
) -> dict[str, Any]:
    """Op 13: Advance a suspended Track B `运` execution session by `fuel_steps`."""
    bridge_opts = _extract_bridge_opts(opts)
    chosen_exec = exec_name if exec_name is not None else exec_session_id
    if isinstance(fuel_steps_or_payload, dict):
        body = dict(fuel_steps_or_payload)
        body.setdefault("session_id", session_id)
        if chosen_exec is not None:
            body.setdefault("exec_name", chosen_exec)
            body.setdefault("exec_session_id", chosen_exec)
    else:
        if isinstance(fuel_steps_or_payload, bool) or not isinstance(fuel_steps_or_payload, int) or fuel_steps_or_payload <= 0:
            raise ValueError("fuel_steps must be a positive int")
        body = {
            "session_id": session_id,
            "fuel_steps": fuel_steps_or_payload,
        }
        if chosen_exec is not None:
            body["exec_name"] = chosen_exec
            body["exec_session_id"] = chosen_exec
    body.update(opts)
    return invoke_seed_op(SeedOps.STEP_TURING_QUANTUM, body, **bridge_opts)


def diff_arbitrary_steps(
    from_step_idx_or_payload: int | dict[str, Any],
    to_step_idx: int | None = None,
    *,
    session_id: str = "default",
    **opts: Any,
) -> dict[str, Any]:
    """Op 14: Compare persistent `StateRoots` and four accounts between any two glyph indices."""
    bridge_opts = _extract_bridge_opts(opts)
    if isinstance(from_step_idx_or_payload, dict):
        body = dict(from_step_idx_or_payload)
        body.setdefault("session_id", session_id)
    else:
        if (
            isinstance(from_step_idx_or_payload, bool)
            or not isinstance(from_step_idx_or_payload, int)
            or from_step_idx_or_payload < 0
            or isinstance(to_step_idx, bool)
            or not isinstance(to_step_idx, int)
            or to_step_idx < 0
        ):
            raise ValueError("from_step_idx and to_step_idx must be non-negative ints")
        body = {
            "session_id": session_id,
            "from_step_idx": from_step_idx_or_payload,
            "to_step_idx": to_step_idx,
        }
    body.update(opts)
    return invoke_seed_op(SeedOps.DIFF_ARBITRARY_STEPS, body, **bridge_opts)


def session_stats_and_gc(
    action_or_payload: str | dict[str, Any] = "stats",
    *,
    session_id: str = "default",
    **opts: Any,
) -> dict[str, Any]:
    """Op 15: Query `SessionSlab` statistics, compact orphan DAG nodes, or drop a session."""
    bridge_opts = _extract_bridge_opts(opts)
    if isinstance(action_or_payload, dict):
        body = dict(action_or_payload)
        body.setdefault("session_id", session_id)
    else:
        if action_or_payload not in ("stats", "compact", "drop"):
            raise ValueError(f"action must be 'stats', 'compact', or 'drop', got {action_or_payload!r}")
        body = {"session_id": session_id, "action": action_or_payload}
    body.update(opts)
    return invoke_seed_op(SeedOps.SESSION_STATS_AND_GC, body, **bridge_opts)


def run_f7_calculus(
    payload: dict[str, Any],
    *,
    session_id: str = "default",
    **opts: Any,
) -> dict[str, Any]:
    """Op 16: Evaluate `导` differential ring / `F7` zero-float `BigRat` interval bracketing."""
    if not isinstance(payload, dict):
        raise TypeError("payload must be a JSON object")
    bridge_opts = _extract_bridge_opts(opts)
    body = dict(payload)
    body.setdefault("session_id", session_id)
    body.update(opts)
    return invoke_seed_op(SeedOps.F7_CALCULUS_EVAL, body, **bridge_opts)


def query_full_glyph_delta(
    source_or_payload: str | dict[str, Any],
    step_idx: int = 0,
    *,
    session_id: str = "default",
    zoom_level: str = "macro",
    include_neighbors: int = 0,
    fuel_quantum: int | None = None,
    canon: str = CANON_VERSION_05,
    **opts: Any,
) -> dict[str, Any]:
    """Query lossless structured `FullGlyphDelta` for `step_idx` of a Wen 4.0 document.

    When given a source string (or a payload containing `source`/`text`), executes
    `Op 10 (session_update_text)` followed by `Op 11 (inspect_glyph_step)` inside a
    single live WASM `SessionSlab` instance. When given an existing session query
    dict without `source`/`text`, routes directly to `Op 11`.
    """
    bridge_opts = _extract_bridge_opts(opts)
    if isinstance(source_or_payload, dict) and "source" not in source_or_payload and "text" not in source_or_payload:
        return inspect_glyph_step(
            source_or_payload,
            session_id=session_id,
            zoom_level=zoom_level,
            include_neighbors=include_neighbors,
            **opts,
            **bridge_opts,
        )
    upd_body = _build_session_update_body(
        source_or_payload,
        session_id=session_id,
        fuel_quantum=fuel_quantum,
        canon=canon,
    )
    insp_body = _build_inspect_glyph_body(
        step_idx,
        session_id=str(upd_body.get("session_id", session_id)),
        zoom_level=zoom_level,
        include_neighbors=include_neighbors,
        extra=opts,
    )
    _, step_res = invoke_seed_batch(
        [
            (SeedOps.SESSION_UPDATE_TEXT, upd_body),
            (SeedOps.INSPECT_GLYPH_STEP, insp_body),
        ],
        **bridge_opts,
    )
    return step_res


def stream_full_glyph_deltas(
    source: str,
    *,
    session_id: str = "default",
    zoom_level: str = "macro",
    fuel_quantum: int | None = None,
    canon: str = CANON_VERSION_05,
    **opts: Any,
) -> dict[str, Any]:
    """Capture the complete per-glyph `FullGlyphDelta` (`ΔΦ · Δ信 · Δ变 · Δ子`) stream for `source`."""
    if not isinstance(source, str):
        raise TypeError("source must be a Wen 4.0 string")
    if zoom_level not in ("macro", "atomic"):
        raise ValueError(f"zoom_level must be 'macro' or 'atomic', got {zoom_level!r}")
    bridge_opts = _extract_bridge_opts(opts)
    call_extra = dict(opts)
    if zoom_level == "atomic":
        call_extra.setdefault("include_zoom_micro", True)
    upd_body = _build_session_update_body(
        source,
        session_id=session_id,
        fuel_quantum=fuel_quantum,
        canon=canon,
        extra=call_extra,
    )
    first = invoke_seed_op(SeedOps.SESSION_UPDATE_TEXT, upd_body, **bridge_opts)
    inline_list = (
        first.get("full_glyph_deltas")
        if isinstance(first.get("full_glyph_deltas"), list)
        else (
            first.get("frames")
            if isinstance(first.get("frames"), list)
            else (first.get("deltas") if isinstance(first.get("deltas"), list) else first.get("transitions"))
        )
    )
    if isinstance(inline_list, list) and inline_list:
        first_item = inline_list[0]
        if isinstance(first_item, dict) and (
            "accounts" in first_item or "ΔΦ" in first_item or "delta_phi" in first_item
        ):
            return {**first, "full_glyph_deltas": inline_list}

    count_raw = first.get("frame_count", first.get("glyph_count", first.get("step_count", first.get("total_steps", 0))))
    count = int(count_raw) if isinstance(count_raw, int) and not isinstance(count_raw, bool) else 0
    if count <= 0:
        return {**first, "full_glyph_deltas": list(inline_list) if isinstance(inline_list, list) else []}

    calls: list[tuple[int, dict[str, Any] | str]] = [(SeedOps.SESSION_UPDATE_TEXT, upd_body)]
    for idx in range(count):
        calls.append(
            (
                SeedOps.INSPECT_GLYPH_STEP,
                _build_inspect_glyph_body(idx, session_id=session_id, zoom_level=zoom_level),
            )
        )
    batch_out = invoke_seed_batch(calls, **bridge_opts)
    return {**batch_out[0], "full_glyph_deltas": batch_out[1:]}


_SYNTAX_COMBINATOR_GLYPHS: frozenset[str] = frozenset({
    "所", "者", "使", "令", "以", "于", "临", "退临", "其", "零省略",
})


def query_syntax_focus_trace(
    source_or_payload: str | dict[str, Any],
    *,
    session_id: str = "default",
    zoom_level: str = "macro",
    fuel_quantum: int | None = None,
    canon: str = CANON_VERSION_05,
    **opts: Any,
) -> dict[str, Any]:
    """Query `I × 临` FocusStack frames, combinator transitions, and ellipsis warnings."""
    bridge_opts = _extract_bridge_opts(opts)
    if isinstance(source_or_payload, str):
        raw_res = stream_full_glyph_deltas(
            source_or_payload,
            session_id=session_id,
            zoom_level=zoom_level,
            fuel_quantum=fuel_quantum,
            canon=canon,
            include_focus_stack=True,
            **opts,
            **bridge_opts,
        )
    elif isinstance(source_or_payload, dict) and ("source" in source_or_payload or "text" in source_or_payload):
        src_text = str(source_or_payload.get("source") if "source" in source_or_payload else source_or_payload["text"])
        merged_extra = {
            k: v for k, v in source_or_payload.items()
            if k not in ("source", "text", "session_id", "zoom_level", "fuel_quantum", "canon")
        }
        merged_extra.update(opts)
        raw_res = stream_full_glyph_deltas(
            src_text,
            session_id=str(source_or_payload.get("session_id", session_id)),
            zoom_level=str(source_or_payload.get("zoom_level", zoom_level)),
            fuel_quantum=source_or_payload.get("fuel_quantum", fuel_quantum),
            canon=str(source_or_payload.get("canon", canon)),
            include_focus_stack=True,
            **merged_extra,
            **bridge_opts,
        )
    elif isinstance(source_or_payload, dict):
        raw_res = inspect_glyph_step(
            source_or_payload,
            session_id=session_id,
            zoom_level=zoom_level,
            include_focus_stack=True,
            **opts,
            **bridge_opts,
        )
    else:
        raise TypeError("source_or_payload must be a Wen 4.0 string or dict")

    _reject_floats(raw_res)
    frames = list(raw_res.get("full_glyph_deltas") or raw_res.get("frames") or raw_res.get("transitions") or [])
    focus_stack: list[Any] = list(raw_res.get("focus_stack") or [])
    combinator_events: list[dict[str, Any]] = list(raw_res.get("combinator_events") or [])
    ellipsis_warnings: list[dict[str, Any]] = list(raw_res.get("ellipsis_warnings") or [])

    for idx, frame in enumerate(frames):
        if not isinstance(frame, dict):
            continue
        if any(k in frame for k in _FORBIDDEN_BITMAP_KEYS):
            raise SeedBridgeError("Fixed-bit W4TR bitmap compression forbidden in syntax_focus_trace")
        acc = frame.get("accounts") if isinstance(frame.get("accounts"), dict) else frame
        d_phi = acc.get("ΔΦ") if isinstance(acc.get("ΔΦ"), dict) else (frame.get("delta_phi") if isinstance(frame.get("delta_phi"), dict) else {})
        d_info = acc.get("Δ信") if isinstance(acc.get("Δ信"), dict) else (frame.get("delta_info") if isinstance(frame.get("delta_info"), dict) else {})
        d_chg = acc.get("Δ变") if isinstance(acc.get("Δ变"), dict) else (frame.get("delta_change") if isinstance(frame.get("delta_change"), dict) else {})
        if isinstance(d_chg.get("focus_stack"), list):
            focus_stack = list(d_chg["focus_stack"])
        elif isinstance(d_info.get("focus_stack"), list):
            focus_stack = list(d_info["focus_stack"])

        if isinstance(d_chg.get("combinator_events"), list):
            for ev in d_chg["combinator_events"]:
                if isinstance(ev, dict):
                    combinator_events.append(ev)
        elif str(frame.get("glyph") or "") in _SYNTAX_COMBINATOR_GLYPHS:
            combinator_events.append({
                "step_idx": frame.get("step_idx", idx),
                "glyph": frame.get("glyph"),
                "verdict": d_phi.get("verdict", frame.get("verdict", "定")),
                "error_code": d_phi.get("error_code"),
            })

        err_code = d_phi.get("error_code") or frame.get("error_code")
        if err_code in ("E-WEN4-ELLIPSIS-AMBIG", "E-WEN4-PRONOUN-AMBIG"):
            ellipsis_warnings.append({
                "step_idx": frame.get("step_idx", idx),
                "glyph": frame.get("glyph"),
                "verdict": d_phi.get("verdict", "缺"),
                "error_code": err_code,
                "tied_candidates": d_info.get("tied_candidates", []),
            })

    return {
        "ok": bool(raw_res.get("ok", True)),
        "session_id": str(raw_res.get("session_id", session_id)),
        "focus_stack": focus_stack,
        "combinator_events": combinator_events,
        "ellipsis_warnings": ellipsis_warnings,
        "overall_verdict": raw_res.get("overall_verdict", raw_res.get("verdict")),
        "error_code": raw_res.get("error_code") or (ellipsis_warnings[0]["error_code"] if ellipsis_warnings else None),
        "full_glyph_deltas": frames,
        "raw": raw_res,
    }


def query_analogy_yu_ledger(
    source_or_payload: str | dict[str, Any],
    *,
    session_id: str = "default",
    analogy_name: str | None = None,
    dim: str | None = None,
    canon: str = CANON_VERSION_05,
    **opts: Any,
) -> dict[str, Any]:
    """Query `立喻曰` (`DECL-09`) dual ledger (`preserved_invariants` / `dropped_fibers`) & `喻逾其界` alarms."""
    bridge_opts = _extract_bridge_opts(opts)
    extra_query: dict[str, Any] = {"include_analogy_yu": True}
    if analogy_name is not None:
        extra_query["analogy_name"] = analogy_name
    if dim is not None:
        extra_query["dim"] = dim

    if isinstance(source_or_payload, str):
        raw_res = stream_full_glyph_deltas(
            source_or_payload,
            session_id=session_id,
            canon=canon,
            **extra_query,
            **opts,
            **bridge_opts,
        )
    elif isinstance(source_or_payload, dict) and ("source" in source_or_payload or "text" in source_or_payload):
        src_text = str(source_or_payload.get("source") if "source" in source_or_payload else source_or_payload["text"])
        merged_extra = {
            k: v for k, v in source_or_payload.items()
            if k not in ("source", "text", "session_id", "canon")
        }
        merged_extra.update(extra_query)
        merged_extra.update(opts)
        raw_res = stream_full_glyph_deltas(
            src_text,
            session_id=str(source_or_payload.get("session_id", session_id)),
            canon=str(source_or_payload.get("canon", canon)),
            **merged_extra,
            **bridge_opts,
        )
    elif isinstance(source_or_payload, dict):
        body = {**source_or_payload, **extra_query, **opts}
        raw_res = invoke_seed_op(SeedOps.EVAL_ANALOGY, body, **bridge_opts)
    else:
        raise TypeError("source_or_payload must be a Wen 4.0 string or dict")

    _reject_floats(raw_res)
    yu_root = raw_res.get("yu_ledger") if isinstance(raw_res.get("yu_ledger"), dict) else raw_res
    analogies: list[Any] = list(yu_root.get("analogies") or [])
    compositions: list[Any] = list(yu_root.get("compositions") or [])
    queries: list[Any] = list(yu_root.get("queries") or [])
    overreach_alarms: list[Any] = list(yu_root.get("overreach_alarms") or [])
    unaudited_dims: list[Any] = list(yu_root.get("unaudited_dims") or [])

    frames = list(raw_res.get("full_glyph_deltas") or raw_res.get("frames") or raw_res.get("transitions") or [])
    for idx, frame in enumerate(frames):
        if not isinstance(frame, dict):
            continue
        if any(k in frame for k in _FORBIDDEN_BITMAP_KEYS):
            raise SeedBridgeError("Fixed-bit W4TR bitmap compression forbidden in analogy_yu_ledger")
        acc = frame.get("accounts") if isinstance(frame.get("accounts"), dict) else frame
        d_phi = acc.get("ΔΦ") if isinstance(acc.get("ΔΦ"), dict) else (frame.get("delta_phi") if isinstance(frame.get("delta_phi"), dict) else {})
        d_info = acc.get("Δ信") if isinstance(acc.get("Δ信"), dict) else (frame.get("delta_info") if isinstance(frame.get("delta_info"), dict) else {})
        if isinstance(d_info.get("yu_analogy"), dict) and not analogies:
            analogies.append(d_info["yu_analogy"])
        err_code = d_phi.get("error_code") or frame.get("error_code")
        if err_code == "E-YU-OUT-OF-FIDELITY":
            overreach_alarms.append({
                "step_idx": frame.get("step_idx", idx),
                "glyph": frame.get("glyph"),
                "verdict": d_phi.get("verdict", "悖"),
                "error_code": "E-YU-OUT-OF-FIDELITY",
            })
        elif err_code == "E-YU-UNAUDITED-DIM":
            unaudited_dims.append({
                "step_idx": frame.get("step_idx", idx),
                "glyph": frame.get("glyph"),
                "verdict": d_phi.get("verdict", "缺"),
                "error_code": "E-YU-UNAUDITED-DIM",
            })

    return {
        "ok": bool(raw_res.get("ok", True)),
        "session_id": str(raw_res.get("session_id", session_id)),
        "analogies": analogies,
        "compositions": compositions,
        "queries": queries,
        "overreach_alarms": overreach_alarms,
        "unaudited_dims": unaudited_dims,
        "overall_verdict": raw_res.get("overall_verdict", raw_res.get("verdict")),
        "error_code": raw_res.get("error_code") or ("E-YU-OUT-OF-FIDELITY" if overreach_alarms else None),
        "raw": raw_res,
    }


class SeedLiveSession:
    """Persistent stateful `daoli_seed_wasm.wasm` session keeping `SessionSlab` live across calls."""

    def __init__(
        self,
        *,
        session_id: str = "default",
        wasm_path: str | Path | None = None,
        node_bin: str | None = None,
        timeout_s: int = DEFAULT_TIMEOUT_SECONDS,
    ) -> None:
        self.session_id = session_id
        self._wasm_path = wasm_path
        self._node_bin = node_bin
        self._timeout_s = timeout_s
        self._proc: subprocess.Popen[bytes] | None = None

    def _ensure_open(self) -> subprocess.Popen[bytes]:
        if self._proc is not None and self._proc.poll() is None:
            return self._proc
        if not _HOST_MJS.is_file():
            raise SeedWasmMissingError(f"Missing daoli_host.mjs at {_HOST_MJS}")
        resolved_wasm = resolve_seed_wasm_path(self._wasm_path)
        self._proc = subprocess.Popen(
            [
                resolve_node_bin(self._node_bin),
                "--no-maglev",
                "--input-type=module",
                "-e",
                _NODE_STREAM_SERVER_SNIPPET,
                _HOST_MJS.as_uri(),
                str(resolved_wasm),
            ],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        return self._proc

    def invoke(self, op: int, payload: dict[str, Any] | str = "") -> dict[str, Any]:
        """Invoke `op` against the persistent WASM instance."""
        if isinstance(op, bool) or not isinstance(op, int):
            raise TypeError("op must be an integer")
        proc = self._ensure_open()
        if proc.stdin is None or proc.stdout is None:
            raise SeedBridgeError("SeedLiveSession stdio pipes unavailable")
        payload_json = encode_payload_no_floats(payload).decode("utf-8")
        frame = encode_payload_no_floats({"op": int(op), "payload_json": payload_json}) + b"\n"
        proc.stdin.write(frame)
        proc.stdin.flush()
        line = proc.stdout.readline()
        if not line:
            err = proc.stderr.read().decode("utf-8", errors="replace").strip() if proc.stderr else ""
            raise SeedBridgeError(f"SeedLiveSession worker exited unexpectedly: {err}")
        envelope = json.loads(line.decode("utf-8"), parse_constant=_reject_nonfinite)
        if not isinstance(envelope, dict) or not envelope.get("ok"):
            raise SeedBridgeError(f"SeedLiveSession error on op={op}: {envelope!r}")
        return decode_response_exact(str(envelope["raw"]))

    def update_text(
        self,
        source: str | dict[str, Any],
        *,
        edit_byte_offset: int | None = None,
        fuel_quantum: int | None = None,
        canon: str = CANON_VERSION_05,
        **extra: Any,
    ) -> dict[str, Any]:
        body = _build_session_update_body(
            source,
            session_id=self.session_id,
            edit_byte_offset=edit_byte_offset,
            fuel_quantum=fuel_quantum,
            canon=canon,
            extra=extra,
        )
        return self.invoke(SeedOps.SESSION_UPDATE_TEXT, body)

    def inspect_glyph(
        self,
        step_idx: int,
        *,
        zoom_level: str = "macro",
        include_neighbors: int = 0,
        **extra: Any,
    ) -> dict[str, Any]:
        body = _build_inspect_glyph_body(
            step_idx,
            session_id=self.session_id,
            zoom_level=zoom_level,
            include_neighbors=include_neighbors,
            extra=extra,
        )
        return self.invoke(SeedOps.INSPECT_GLYPH_STEP, body)

    def scrub_tick(
        self,
        target_tick: int,
        *,
        exec_session_id: str = "default",
        window_radius: int = 64,
    ) -> dict[str, Any]:
        return self.invoke(
            SeedOps.SCRUB_TURING_TICK,
            {
                "session_id": self.session_id,
                "exec_session_id": exec_session_id,
                "target_tick": target_tick,
                "window_radius": window_radius,
            },
        )

    def step_quantum(self, fuel_steps: int = 16384, *, exec_session_id: str = "default") -> dict[str, Any]:
        return self.invoke(
            SeedOps.STEP_TURING_QUANTUM,
            {
                "session_id": self.session_id,
                "exec_session_id": exec_session_id,
                "fuel_steps": fuel_steps,
            },
        )

    def diff_steps(self, from_step_idx: int, to_step_idx: int) -> dict[str, Any]:
        return self.invoke(
            SeedOps.DIFF_ARBITRARY_STEPS,
            {
                "session_id": self.session_id,
                "from_step_idx": from_step_idx,
                "to_step_idx": to_step_idx,
            },
        )

    def stats(self, action: str = "stats") -> dict[str, Any]:
        if action not in ("stats", "compact", "drop"):
            raise ValueError(f"Unsupported session action: {action!r}")
        return self.invoke(SeedOps.SESSION_STATS_AND_GC, {"session_id": self.session_id, "action": action})

    def f7_calculus(self, payload: dict[str, Any]) -> dict[str, Any]:
        body = dict(payload)
        body.setdefault("session_id", self.session_id)
        return self.invoke(SeedOps.F7_CALCULUS_EVAL, body)

    def close(self) -> None:
        if self._proc is not None:
            proc = self._proc
            self._proc = None
            try:
                if proc.stdin is not None:
                    proc.stdin.close()
                proc.wait(timeout=2)
            except Exception:
                proc.kill()
                proc.wait()

    def __enter__(self) -> SeedLiveSession:
        self._ensure_open()
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()
