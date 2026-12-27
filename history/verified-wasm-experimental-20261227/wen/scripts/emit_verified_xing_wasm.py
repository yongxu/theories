#!/usr/bin/env python3
"""Emit, validate, and check Lean-compiled `daoli_verified_xing.wasm`.

Extracts `Dao.Alignment.Runtime.XingWasmModule.verifiedXingWasmBytes` directly from
Lean 4 (`lean --run`), validates the resulting WebAssembly 1.0 binary via Node/V8:
  - `WebAssembly.validate`
  - zero-float opcode scan (`scanZeroFloatWasm` from `wen/runtime/daoli_host.mjs`)
  - zero imports (`WebAssembly.Module.imports(mod).length === 0`)
  - 1 page (`65536` B) exported linear memory (`memory`)
  - exact 20 exported `Xing` checking functions across all 4 layers

Pure Python 3 standard library only. `python3 -B -O` safe (zero bare `assert`s,
zero floats, zero host-path leaks in JSON outputs).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from typing import Any, Sequence


REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_LEAN_SOURCE_REL = Path("formal") / "Dao" / "Alignment" / "Runtime" / "XingWasmModule.lean"
HOST_MJS_REL = Path("wen") / "runtime" / "daoli_host.mjs"
MANIFEST_SCHEMA = "daoli-verified-xing-wasm-manifest/v1"

EXPECTED_WALL_EXPORTS: tuple[str, ...] = (
    "wall_valid",
    "wall_join",
    "wall_le",
    "wall_is_pure_li",
    "wall_contains",
    "wall_allows_fix",
    "wall_item_admit_ok",
)

EXPECTED_LEVEL_EXPORTS: tuple[str, ...] = (
    "validate_level_dag",
    "level_eval",
    "level_can_be_zero",
    "level_leq_dec",
    "level_eq_dec",
    "level_is_always_zero",
)

EXPECTED_TM_EXPORTS: tuple[str, ...] = (
    "validate_tm_dag",
    "tm_wall_of",
    "tm_wall_ok",
    "tm_is_closed",
    "tm_prescan_item",
)

EXPECTED_TYPE_EXPORTS: tuple[str, ...] = (
    "xing_check_prop_type",
    "xing_check_sort_eq",
)

EXPECTED_FUNC_EXPORTS: tuple[str, ...] = (
    EXPECTED_WALL_EXPORTS
    + EXPECTED_LEVEL_EXPORTS
    + EXPECTED_TM_EXPORTS
    + EXPECTED_TYPE_EXPORTS
)

EXPECTED_ABI: dict[str, int] = {
    "memory_pages": 1,
    "memory_bytes": 65536,
    "caller_end": 32768,
    "max_level_nodes": 128,
    "max_level_params": 16,
    "max_level_split_params": 12,
    "level_node_size": 24,
    "max_tm_nodes": 128,
    "max_sig_items": 128,
    "tm_node_size": 32,
    "max_type_depth": 32,
    "scratch_norm": 32768,
    "scratch_eval_val": 51200,
    "scratch_params": 52224,
    "scratch_rhs": 53248,
    "scratch_split": 54272,
    "scratch_tm_aux": 54400,
    "scratch_tm_aux2": 55424,
    "scratch_ctx": 56448,
    "scratch_level_tmp": 56704,
    "scratch_next_lvl": 59776,
    "scratch_sort_out": 59784,
}

THEOREM_ANCHORS: tuple[str, ...] = (
    "Dao.Alignment.Runtime.XingWasmModule.verifiedXingWasm_wf",
    "Dao.Alignment.Runtime.XingWasmModule.verifiedXingWasm_zero_imports",
    "Dao.Alignment.Runtime.XingWasmModule.verifiedXingWasm_roundtrip",
    "Dao.Alignment.Runtime.XingWasmModule.verifiedXingWasm_zero_floats",
    "Dao.Alignment.Runtime.XingWasmModule.verifiedXingWasm_levelLeqDec_sound",
    "Dao.Alignment.Runtime.XingWasmModule.verifiedXingWasm_levelEqDec_sound",
    "Dao.Alignment.Runtime.XingWasmModule.verifiedXingWasm_levelIsAlwaysZero_sound",
    "Dao.Alignment.Runtime.XingWasmModule.verifiedXingWasm_refines_tmPrescanItem",
    "Dao.Alignment.Runtime.XingWasmModule.verifiedXingWasm_xingCheckPropType_sound",
    "Dao.Alignment.Runtime.XingWasmModule.verifiedXingWasm_xingCheckSortEq_sound",
    "Dao.Alignment.Runtime.XingWasmModule.verifiedXingWasm_bytecode_endToEnd_sound",
)

_EMIT_LEAN_SOURCE = """\
import Dao.Alignment.Runtime.XingWasmModule

open Dao.Alignment.Runtime.XingWasmModule

def main (args : List String) : IO Unit := do
  match args with
  | [outPath] =>
    let bytes : List Nat := verifiedXingWasmBytes
    let mut arr : ByteArray := ByteArray.emptyWithCapacity bytes.length
    for b in bytes do
      arr := arr.push (UInt8.ofNat b)
    IO.FS.writeBinFile outPath arr
  | _ =>
    throw (IO.userError "Usage: lean --run EmitVerifiedXingWasm.lean <out.wasm>")
"""

_NODE_VALIDATE_JS = r"""
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

const [hostPath, wasmPath] = process.argv.slice(2);
const { scanZeroFloatWasm } = await import(pathToFileURL(hostPath).href);
const bytes = new Uint8Array(readFileSync(wasmPath));

if (!WebAssembly.validate(bytes)) {
  throw new Error('WebAssembly.validate returned false');
}
scanZeroFloatWasm(bytes, 'daoli_verified_xing.wasm');

const mod = new WebAssembly.Module(bytes);
const imports = WebAssembly.Module.imports(mod);
if (imports.length !== 0) {
  throw new Error(`Expected 0 imports, got ${imports.length}`);
}

const rawExports = WebAssembly.Module.exports(mod);
const inst = await WebAssembly.instantiate(mod, {});
const mem = inst.exports.memory;
if (!(mem instanceof WebAssembly.Memory)) {
  throw new Error('Missing exported linear memory');
}
const memBytes = mem.buffer.byteLength;
if (memBytes % 65536 !== 0) {
  throw new Error(`Unexpected linear memory byteLength: ${memBytes}`);
}

const exportsSorted = rawExports
  .map((item) => ({ name: String(item.name), kind: String(item.kind) }))
  .sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0));

const out = {
  webassembly_validate: true,
  zero_imports: true,
  zero_floats: true,
  memory_pages: memBytes / 65536,
  memory_bytes: memBytes,
  exports: exportsSorted,
};
process.stdout.write(JSON.stringify(out));
"""


def _resolve_node_bin(explicit: str | Path | None = None) -> str:
    if explicit is not None:
        return str(explicit)
    found = shutil.which("node")
    if found:
        return found
    for cand in ("/opt/homebrew/bin/node", "/usr/local/bin/node", "/usr/bin/node"):
        if Path(cand).is_file():
            return cand
    raise RuntimeError("node binary not found in PATH")


def find_lean_env(repo_root: Path | None = None) -> tuple[list[str], dict[str, str]]:
    """Locate `lean` and configure `LEAN_PATH` for compiled `XingWasmModule.olean`."""
    root = (repo_root or REPO_ROOT).resolve()
    lean_cmd: list[str]
    lean_bin = shutil.which("lean")
    if lean_bin:
        lean_cmd = [lean_bin]
    else:
        elan_lean = Path.home() / ".elan" / "bin" / "lean"
        if not elan_lean.is_file():
            raise RuntimeError("lean binary not found in PATH or ~/.elan/bin/lean")
        lean_cmd = [str(elan_lean)]

    main_lib = root / "formal" / ".lake" / "build" / "lib" / "lean"
    core_lib = root / "formal" / "core-isolated" / ".lake" / "build" / "lib" / "lean"
    olean_rel = Path("Dao") / "Alignment" / "Runtime" / "XingWasmModule.olean"
    paths: list[str] = []
    if (main_lib / olean_rel).is_file():
        paths.append(str(main_lib))
    if (core_lib / olean_rel).is_file() and str(core_lib) not in paths:
        paths.append(str(core_lib))
    if not paths:
        raise RuntimeError(
            "Compiled Dao.Alignment.Runtime.XingWasmModule.olean not found; "
            "run `cd formal && ./lakew build Dao.Alignment.Runtime.XingWasmModule`"
        )
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(paths)
    return lean_cmd, env


def emit_wasm_bytes_from_lean(repo_root: Path | None = None, timeout_s: int = 120) -> bytes:
    """Invoke `lean --run` to extract `verifiedXingWasmBytes` from Lean 4."""
    root = (repo_root or REPO_ROOT).resolve()
    lean_cmd, lean_env = find_lean_env(root)
    with tempfile.TemporaryDirectory(prefix="emit_verified_xing_") as tmp:
        tmp_dir = Path(tmp)
        lean_src = tmp_dir / "EmitVerifiedXingWasm.lean"
        out_wasm = tmp_dir / "daoli_verified_xing.wasm"
        lean_src.write_text(_EMIT_LEAN_SOURCE, encoding="utf-8")
        proc = subprocess.run(
            lean_cmd + ["--run", str(lean_src), str(out_wasm)],
            cwd=str(root / "formal"),
            env=lean_env,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        if proc.returncode != 0:
            detail = (proc.stderr or proc.stdout or "").strip()[:400]
            raise RuntimeError(f"Lean emitter failed ({proc.returncode}): {detail}")
        if not out_wasm.is_file():
            raise RuntimeError("Lean emitter exited 0 without producing output WASM")
        return out_wasm.read_bytes()


def validate_verified_xing_wasm(
    wasm_bytes: bytes,
    *,
    repo_root: Path | None = None,
    node_bin: str | Path | None = None,
    timeout_s: int = 30,
) -> dict[str, Any]:
    """Validate `daoli_verified_xing.wasm` via Node WebAssembly.validate + zero-float + 0-import + ABI."""
    root = (repo_root or REPO_ROOT).resolve()
    host_mjs = root / HOST_MJS_REL
    if not host_mjs.is_file():
        raise RuntimeError(f"Missing WASM host helper: {HOST_MJS_REL.as_posix()}")
    resolved_node = _resolve_node_bin(node_bin)

    with tempfile.TemporaryDirectory(prefix="validate_verified_xing_") as tmp:
        tmp_dir = Path(tmp)
        wasm_file = tmp_dir / "daoli_verified_xing.wasm"
        js_file = tmp_dir / "validate.mjs"
        wasm_file.write_bytes(wasm_bytes)
        js_file.write_text(_NODE_VALIDATE_JS, encoding="utf-8")
        proc = subprocess.run(
            [resolved_node, "--no-maglev", str(js_file), str(host_mjs), str(wasm_file)],
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        if proc.returncode != 0:
            detail = (proc.stderr or proc.stdout or "").strip()[:400]
            raise RuntimeError(f"WASM validation failed ({proc.returncode}): {detail}")
        info = json.loads(proc.stdout)

    if int(info.get("memory_pages", 0)) != 1 or int(info.get("memory_bytes", 0)) != 65536:
        raise RuntimeError(
            f"Expected 1 page (65536 bytes) of linear memory, got "
            f"{info.get('memory_pages')} pages ({info.get('memory_bytes')} bytes)"
        )

    export_map = {
        str(item["name"]): str(item["kind"])
        for item in (info.get("exports") or [])
        if isinstance(item, dict)
    }
    if export_map.get("memory") != "memory":
        raise RuntimeError("Missing exported 'memory' (kind=memory)")
    expected_all = set(EXPECTED_FUNC_EXPORTS) | {"memory"}
    actual_all = set(export_map.keys())
    if actual_all != expected_all:
        missing = sorted(expected_all - actual_all)
        extra = sorted(actual_all - expected_all)
        raise RuntimeError(f"Export mismatch: missing={missing} extra={extra}")
    for fn_name in EXPECTED_FUNC_EXPORTS:
        if export_map.get(fn_name) != "function":
            raise RuntimeError(f"Export '{fn_name}' has kind {export_map.get(fn_name)!r}, expected 'function'")

    return info


def _compute_lean_source_sha256(repo_root: Path | None = None) -> str:
    root = (repo_root or REPO_ROOT).resolve()
    lean_path = root / DEFAULT_LEAN_SOURCE_REL
    if not lean_path.is_file():
        raise RuntimeError(f"Missing Lean source: {DEFAULT_LEAN_SOURCE_REL.as_posix()}")
    return hashlib.sha256(lean_path.read_bytes()).hexdigest()


def build_manifest_dict(
    wasm_bytes: bytes,
    validation: dict[str, Any],
    *,
    repo_root: Path | None = None,
    lean_source_sha256: str | None = None,
) -> dict[str, Any]:
    """Build deterministic manifest payload (zero floats, zero host paths)."""
    digest = hashlib.sha256(wasm_bytes).hexdigest()
    src_sha = lean_source_sha256 if lean_source_sha256 is not None else _compute_lean_source_sha256(repo_root)
    return {
        "schema": MANIFEST_SCHEMA,
        "module_name": "daoli_verified_xing",
        "lean_module": "Dao.Alignment.Runtime.XingWasmModule",
        "lean_source_sha256": src_sha,
        "lean_export": "verifiedXingWasmBytes",
        "dist_relpath": "wen/web/dist/daoli_verified_xing.wasm",
        "bytes": int(len(wasm_bytes)),
        "sha256": digest,
        "memory_pages": int(validation["memory_pages"]),
        "memory_bytes": int(validation["memory_bytes"]),
        "zero_imports": bool(validation["zero_imports"]),
        "zero_floats": bool(validation["zero_floats"]),
        "webassembly_validate": bool(validation["webassembly_validate"]),
        "exports": list(validation["exports"]),
        "abi": dict(EXPECTED_ABI),
        "theorem_anchors": list(THEOREM_ANCHORS),
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="emit-verified-xing-wasm",
        description="Emit, validate, and check Lean-compiled daoli_verified_xing.wasm.",
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--out",
        default=None,
        help="Emit and validate WASM bytes to the specified output path.",
    )
    mode.add_argument(
        "--check",
        default=None,
        help="Verify that an existing WASM file matches fresh Lean emission byte-for-byte.",
    )
    parser.add_argument(
        "--manifest-out",
        default=None,
        help="Optional path to write the deterministic JSON manifest.",
    )
    parser.add_argument("--json", action="store_true", dest="as_json", help="Print full JSON result.")
    args = parser.parse_args(argv)

    try:
        wasm_bytes = emit_wasm_bytes_from_lean(REPO_ROOT)
        validation = validate_verified_xing_wasm(wasm_bytes, repo_root=REPO_ROOT)
        manifest = build_manifest_dict(wasm_bytes, validation)

        if args.check is not None:
            check_path = Path(args.check).resolve()
            if not check_path.is_file():
                raise RuntimeError("Target WASM file for --check does not exist")
            disk_bytes = check_path.read_bytes()
            if disk_bytes != wasm_bytes:
                disk_sha = hashlib.sha256(disk_bytes).hexdigest()
                raise RuntimeError(
                    f"Byte mismatch against Lean emission: disk_sha256={disk_sha} lean_sha256={manifest['sha256']}"
                )
            run_mode = "check"
        elif args.out is not None:
            out_path = Path(args.out).resolve()
            out_path.parent.mkdir(parents=True, exist_ok=True)
            out_path.write_bytes(wasm_bytes)
            run_mode = "out"
        else:
            run_mode = "validate"

        if args.manifest_out is not None:
            m_path = Path(args.manifest_out).resolve()
            if args.check is not None and m_path.is_file():
                existing_manifest = json.loads(m_path.read_text(encoding="utf-8"))
                if existing_manifest.get("lean_source_sha256") != manifest["lean_source_sha256"]:
                    raise RuntimeError(
                        f"lean_source_sha256 mismatch: actual={manifest['lean_source_sha256']} "
                        f"manifest={existing_manifest.get('lean_source_sha256')}"
                    )
            m_path.parent.mkdir(parents=True, exist_ok=True)
            m_path.write_text(
                json.dumps(manifest, indent=2, ensure_ascii=False, sort_keys=False) + "\n",
                encoding="utf-8",
            )

        result = {
            "ok": True,
            "mode": run_mode,
            "bytes": manifest["bytes"],
            "sha256": manifest["sha256"],
            "lean_source_sha256": manifest["lean_source_sha256"],
            "exports_count": len(manifest["exports"]),
            "func_exports_count": len(EXPECTED_FUNC_EXPORTS),
            "memory_pages": manifest["memory_pages"],
            "memory_bytes": manifest["memory_bytes"],
            "zero_imports": manifest["zero_imports"],
            "zero_floats": manifest["zero_floats"],
            "webassembly_validate": manifest["webassembly_validate"],
        }
    except Exception as exc:
        err_payload = {"ok": False, "error": str(exc)}
        if args.as_json:
            print(json.dumps(err_payload, ensure_ascii=False))
        else:
            print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    if args.as_json:
        print(json.dumps(result, ensure_ascii=False, indent=2))
    else:
        print(
            f"VERIFIED_XING_WASM_OK ({result['mode']}): "
            f"bytes={result['bytes']} sha256={result['sha256'][:16]}... "
            f"exports={result['exports_count']} ({result['func_exports_count']} funcs + memory, "
            f"0 imports, 0 floats, 1 page = 64 KiB)"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
