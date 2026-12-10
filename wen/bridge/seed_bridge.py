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
    EVAL_CAUSAL_POSET = 17
    EVAL_QUANTUM_F6 = 18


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


_VALID_COMBINATOR_FOCUS_ACTIONS: frozenset[str] = frozenset({
    "push",
    "pop",
    "resolve_unique",
    "resolve_missing",
    "resolve_ambiguous",
})


def _parse_exact_rat(raw: Any, path: str = "$") -> Fraction:
    """Parse exact rational wire value (`"n"`, `"p/q"`, `int`, `Fraction`, `[n, d]`) banning floats/bools."""
    if isinstance(raw, Fraction):
        return raw
    if isinstance(raw, float):
        raise ValueError(f"COMPILE_ERROR:FLOAT_FORBIDDEN at {path}")
    if isinstance(raw, bool):
        raise ValueError(f"Boolean forbidden as exact rational at {path}")
    if isinstance(raw, int):
        return Fraction(raw, 1)
    if isinstance(raw, str):
        s = raw.strip()
        if not s or any(c in s for c in ".eE"):
            raise ValueError(f"Float or empty rational string forbidden at {path}: {raw!r}")
        if "/" in s:
            n_str, d_str = s.split("/", 1)
            n, d = int(n_str), int(d_str)
            if d <= 0:
                raise ValueError(f"Non-positive rational denominator at {path}: {raw!r}")
            return Fraction(n, d)
        return Fraction(int(s), 1)
    if isinstance(raw, dict) and "num" in raw and "den" in raw:
        pair: Any = (raw["num"], raw["den"])
    else:
        pair = raw
    if (
        isinstance(pair, (list, tuple))
        and len(pair) == 2
        and not any(isinstance(x, (bool, float)) for x in pair)
    ):
        n, d = int(pair[0]), int(pair[1])
        if d <= 0:
            raise ValueError(f"Non-positive rational denominator at {path}: {raw!r}")
        return Fraction(n, d)
    raise ValueError(f"Invalid exact rational at {path}: {raw!r}")


def _validate_str_list_bridge(raw: Any, path: str) -> list[str]:
    if not isinstance(raw, list):
        raise SeedBridgeError(f"{path} must be a list of strings")
    out: list[str] = []
    for idx, item in enumerate(raw):
        if not isinstance(item, str) or not item.strip():
            raise SeedBridgeError(f"{path}[{idx}] must be a non-empty string")
        out.append(item)
    return out


def _iter_op10_frames(op10_response: dict[str, Any], *, include_micro: bool = False) -> list[tuple[int, dict[str, Any]]]:
    """Collect structured `FullGlyphDelta` frames from an Op 10 / Op 11 response."""
    if not isinstance(op10_response, dict):
        raise SeedBridgeError("Op 10 response must be a JSON object")
    _reject_floats(op10_response)
    raw_list: list[Any] | None = None
    for key in ("full_glyph_deltas", "frames", "deltas"):
        val = op10_response.get(key)
        if isinstance(val, list):
            raw_list = val
            break
    if raw_list is None:
        if (
            "accounts" in op10_response
            or "delta_info" in op10_response
            or "delta_change" in op10_response
            or "Δ信" in op10_response
            or "Δ变" in op10_response
            or isinstance(op10_response.get("full_glyph_delta"), dict)
            or isinstance(op10_response.get("frame"), dict)
        ):
            raw_list = [op10_response]
        else:
            raw_list = []

    collected: list[tuple[int, dict[str, Any]]] = []

    def _visit(frame_obj: Any, fallback_idx: int) -> None:
        if not isinstance(frame_obj, dict):
            raise SeedBridgeError(f"Frame[{fallback_idx}] must be a JSON object")
        src = (
            frame_obj["full_glyph_delta"]
            if isinstance(frame_obj.get("full_glyph_delta"), dict)
            else (frame_obj["frame"] if isinstance(frame_obj.get("frame"), dict) else frame_obj)
        )
        raw_step = src.get("step_idx", fallback_idx)
        step_idx = raw_step if isinstance(raw_step, int) and not isinstance(raw_step, bool) else fallback_idx
        collected.append((step_idx, src))
        if include_micro:
            zspan = src.get("zoom_span")
            micros = (
                zspan.get("micro_frames")
                if isinstance(zspan, dict) and isinstance(zspan.get("micro_frames"), list)
                else (
                    src.get("subtape")
                    if isinstance(src.get("subtape"), list)
                    else (src.get("sub_deltas") if isinstance(src.get("sub_deltas"), list) else [])
                )
            )
            for m_idx, micro in enumerate(micros):
                _visit(micro, m_idx)

    for idx, item in enumerate(raw_list):
        _visit(item, idx)
    return collected


def _normalize_yu_ledger_entry(raw_led: Any, step_idx: int, path: str) -> dict[str, Any]:
    if not isinstance(raw_led, dict):
        raise SeedBridgeError(f"{path} must be a JSON object")
    for k in ("yu_name", "source_domain", "target_domain"):
        v = raw_led.get(k)
        if not isinstance(v, str) or not v.strip():
            raise SeedBridgeError(f"{path}.{k} must be a non-empty string")
    preserved_qi = _validate_str_list_bridge(raw_led.get("preserved_qi"), f"{path}.preserved_qi")
    discarded_lieyun = _validate_str_list_bridge(raw_led.get("discarded_lieyun"), f"{path}.discarded_lieyun")
    if set(preserved_qi) & set(discarded_lieyun):
        raise SeedBridgeError(f"{path}: preserved_qi and discarded_lieyun must be disjoint")
    raw_slack = raw_led.get("lax_slack")
    lax_slack: Fraction | None
    if raw_slack is None:
        lax_slack = None
    else:
        lax_slack = _parse_exact_rat(raw_slack, f"{path}.lax_slack")
        if lax_slack < 0:
            raise SeedBridgeError(f"{path}.lax_slack must be non-negative")
    raw_dim_map = raw_led.get("dim_map")
    dim_map: list[list[str]] = []
    if raw_dim_map is not None:
        if not isinstance(raw_dim_map, list):
            raise SeedBridgeError(f"{path}.dim_map must be a list of [src, dst] pairs")
        for idx, pair in enumerate(raw_dim_map):
            if (
                not isinstance(pair, (list, tuple))
                or len(pair) != 2
                or not isinstance(pair[0], str)
                or not pair[0].strip()
                or not isinstance(pair[1], str)
                or not pair[1].strip()
            ):
                raise SeedBridgeError(f"{path}.dim_map[{idx}] must be a [str, str] pair")
            dim_map.append([pair[0], pair[1]])
    return {
        "step_idx": step_idx,
        "yu_name": raw_led["yu_name"],
        "source_domain": raw_led["source_domain"],
        "target_domain": raw_led["target_domain"],
        "preserved_qi": preserved_qi,
        "discarded_lieyun": discarded_lieyun,
        "lax_slack": lax_slack,
        "dim_map": dim_map,
    }


def extract_yu_ledgers(
    op10_response: dict[str, Any],
    *,
    include_micro: bool = False,
) -> list[dict[str, Any]]:
    """Extract exact-`Fraction` `YuDualLedger` entries from an Op 10 / Op 11 response.

    Rejects any Python `float` anywhere in the payload and converts `lax_slack`
    strictly to `fractions.Fraction | None`.
    """
    frames = _iter_op10_frames(op10_response, include_micro=include_micro)
    ledgers: list[dict[str, Any]] = []
    for idx, (step_idx, frame) in enumerate(frames):
        accounts = extract_full_glyph_accounts(frame)
        raw_led = accounts["Δ信"].get("yu_ledger")
        if raw_led is not None:
            ledgers.append(_normalize_yu_ledger_entry(raw_led, step_idx, f"frames[{idx}].Δ信.yu_ledger"))
    if not ledgers and isinstance(op10_response.get("yu_ledgers"), list):
        for idx, raw_led in enumerate(op10_response["yu_ledgers"]):
            ledgers.append(_normalize_yu_ledger_entry(raw_led, idx, f"yu_ledgers[{idx}]"))
    return ledgers


def _normalize_yu_violation_entry(raw_viol: Any, step_idx: int, path: str) -> dict[str, Any]:
    if not isinstance(raw_viol, dict):
        raise SeedBridgeError(f"{path} must be a JSON object")
    if raw_viol.get("error_code") != "E-YU-BEYOND-BOUND":
        raise SeedBridgeError(f"{path}.error_code must be 'E-YU-BEYOND-BOUND', got {raw_viol.get('error_code')!r}")
    if raw_viol.get("label") != "喻逾其界":
        raise SeedBridgeError(f"{path}.label must be '喻逾其界', got {raw_viol.get('label')!r}")
    for k in ("yu_name", "target_entity", "offending_dim"):
        v = raw_viol.get(k)
        if not isinstance(v, str) or not v.strip():
            raise SeedBridgeError(f"{path}.{k} must be a non-empty string")
    discarded = _validate_str_list_bridge(raw_viol.get("discarded_lieyun"), f"{path}.discarded_lieyun")
    preserved = _validate_str_list_bridge(raw_viol.get("preserved_qi"), f"{path}.preserved_qi")
    if raw_viol["offending_dim"] not in discarded:
        raise SeedBridgeError(f"{path}: offending_dim {raw_viol['offending_dim']!r} not in discarded_lieyun")
    if raw_viol["offending_dim"] in preserved:
        raise SeedBridgeError(f"{path}: offending_dim {raw_viol['offending_dim']!r} cannot be in preserved_qi")
    return {
        "step_idx": step_idx,
        "error_code": "E-YU-BEYOND-BOUND",
        "label": "喻逾其界",
        "yu_name": raw_viol["yu_name"],
        "target_entity": raw_viol["target_entity"],
        "offending_dim": raw_viol["offending_dim"],
        "discarded_lieyun": discarded,
        "preserved_qi": preserved,
    }


def extract_yu_boundary_violations(
    op10_response: dict[str, Any],
    *,
    include_micro: bool = False,
) -> list[dict[str, Any]]:
    """Extract `喻逾其界` (`E-YU-BEYOND-BOUND`) violation payloads from an Op 10 / Op 11 response.

    Rejects any Python `float` anywhere in the payload.
    """
    frames = _iter_op10_frames(op10_response, include_micro=include_micro)
    violations: list[dict[str, Any]] = []
    for idx, (step_idx, frame) in enumerate(frames):
        accounts = extract_full_glyph_accounts(frame)
        raw_viol = accounts["Δ信"].get("yu_boundary_violation")
        if raw_viol is not None:
            violations.append(
                _normalize_yu_violation_entry(raw_viol, step_idx, f"frames[{idx}].Δ信.yu_boundary_violation")
            )
    if not violations and isinstance(op10_response.get("yu_boundary_violations"), list):
        for idx, raw_viol in enumerate(op10_response["yu_boundary_violations"]):
            violations.append(
                _normalize_yu_violation_entry(raw_viol, idx, f"yu_boundary_violations[{idx}]")
            )
    return violations


def _normalize_focus_event_entry(raw_ev: Any, step_idx: int, path: str) -> dict[str, Any]:
    if not isinstance(raw_ev, dict):
        raise SeedBridgeError(f"{path} must be a JSON object")
    action = raw_ev.get("action")
    if not isinstance(action, str) or action not in _VALID_COMBINATOR_FOCUS_ACTIONS:
        raise SeedBridgeError(f"{path}.action invalid: {action!r}")
    origin = raw_ev.get("origin")
    if not isinstance(origin, str) or not origin.strip():
        raise SeedBridgeError(f"{path}.origin must be a non-empty string")
    candidates = _validate_str_list_bridge(raw_ev.get("candidates"), f"{path}.candidates")
    resolved = raw_ev.get("resolved")
    if resolved is not None and (not isinstance(resolved, str) or not resolved.strip()):
        raise SeedBridgeError(f"{path}.resolved must be a non-empty string or null")
    scope_depth = raw_ev.get("scope_depth")
    weight = raw_ev.get("weight")
    if isinstance(scope_depth, bool) or not isinstance(scope_depth, int) or scope_depth < 0:
        raise SeedBridgeError(f"{path}.scope_depth must be a non-negative int")
    if isinstance(weight, bool) or not isinstance(weight, int) or weight < 0:
        raise SeedBridgeError(f"{path}.weight must be a non-negative int")
    return {
        "step_idx": step_idx,
        "action": action,
        "origin": origin,
        "candidates": candidates,
        "resolved": resolved,
        "scope_depth": scope_depth,
        "weight": weight,
    }


def extract_combinator_focus_events(
    op10_response: dict[str, Any],
    *,
    include_micro: bool = False,
) -> list[dict[str, Any]]:
    """Extract `combinator_focus_events` from `Δ变` accounts of an Op 10 / Op 11 response.

    Rejects any Python `float` anywhere in the payload.
    """
    frames = _iter_op10_frames(op10_response, include_micro=include_micro)
    events: list[dict[str, Any]] = []
    for idx, (step_idx, frame) in enumerate(frames):
        accounts = extract_full_glyph_accounts(frame)
        raw_evs = accounts["Δ变"].get("combinator_focus_events")
        if raw_evs is not None:
            if not isinstance(raw_evs, list):
                raise SeedBridgeError(f"frames[{idx}].Δ变.combinator_focus_events must be a list")
            for ev_idx, ev in enumerate(raw_evs):
                events.append(
                    _normalize_focus_event_entry(
                        ev,
                        step_idx,
                        f"frames[{idx}].Δ变.combinator_focus_events[{ev_idx}]",
                    )
                )
    if not events and isinstance(op10_response.get("combinator_focus_events"), list):
        for ev_idx, ev in enumerate(op10_response["combinator_focus_events"]):
            events.append(_normalize_focus_event_entry(ev, 0, f"combinator_focus_events[{ev_idx}]"))
    return events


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


def eval_causal_poset(
    payload: dict[str, Any],
    *,
    session_id: str = "default",
    **opts: Any,
) -> dict[str, Any]:
    """Op 17: Evaluate Wave 1 causal poset (`先/隔`) or cyclic feedback (`互饲`) witness."""
    if not isinstance(payload, dict):
        raise TypeError("payload must be a JSON object")
    bridge_opts = _extract_bridge_opts(opts)
    body = dict(payload)
    body.setdefault("session_id", session_id)
    body.update(opts)
    return invoke_seed_op(SeedOps.EVAL_CAUSAL_POSET, body, **bridge_opts)


def eval_quantum_f6(
    payload: dict[str, Any],
    *,
    session_id: str = "default",
    **opts: Any,
) -> dict[str, Any]:
    """Op 18: Evaluate Wave 2 exact `Q(sqrt(2), i)` quantum `F6` witness."""
    if not isinstance(payload, dict):
        raise TypeError("payload must be a JSON object")
    bridge_opts = _extract_bridge_opts(opts)
    body = dict(payload)
    body.setdefault("session_id", session_id)
    body.update(opts)
    return invoke_seed_op(SeedOps.EVAL_QUANTUM_F6, body, **bridge_opts)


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

    def eval_causal_poset(self, payload: dict[str, Any]) -> dict[str, Any]:
        body = dict(payload)
        body.setdefault("session_id", self.session_id)
        return self.invoke(SeedOps.EVAL_CAUSAL_POSET, body)

    def eval_quantum_f6(self, payload: dict[str, Any]) -> dict[str, Any]:
        body = dict(payload)
        body.setdefault("session_id", self.session_id)
        return self.invoke(SeedOps.EVAL_QUANTUM_F6, body)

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
