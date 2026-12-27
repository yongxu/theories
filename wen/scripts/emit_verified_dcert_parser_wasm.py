#!/usr/bin/env python3
"""Reproducible offline emitter and validator for `daoli_verified_dcert_parser.wasm`.

Extracts `Dao.Alignment.Runtime.DcertWasmParser.dcertParserWasmBytes` via `lean --run`
(from the compiled `#[]` zero-axiom Lean 4 module), validates the emitted WASM 1.0 binary
with Node (`WebAssembly.validate`, `scanZeroFloatWasm`, `imports.length === 0`, 1-page
65536-byte memory, and expected DCERT parser binary ABI exports), and writes/checks
`wen/spec/verified_dcert_parser_wasm_manifest.json`.

Pure Python 3 standard library only. Zero floats, zero bare `assert` statements,
zero semicolons, <= 100 columns, and zero host-path leaks in emitted manifests.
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
DEFAULT_WASM_REL = Path("wen") / "web" / "dist" / "daoli_verified_dcert_parser.wasm"
DEFAULT_MANIFEST_REL = Path("wen") / "spec" / "verified_dcert_parser_wasm_manifest.json"
DEFAULT_LEAN_SOURCE_REL = Path("formal") / "Dao" / "Alignment" / "Runtime" / "DcertWasmParser.lean"
HOST_MJS_REL = Path("wen") / "runtime" / "daoli_host.mjs"
MANIFEST_SCHEMA = "daoli-verified-dcert-parser-wasm-manifest/v1"

EXPECTED_EXPORTS: tuple[str, ...] = (
    "skip_str",
    "skip_taint_set",
    "skip_taint",
    "skip_level",
    "skip_constraints",
    "skip_term",
    "skip_decl",
    "parse_dcert_bin",
)

EXPECTED_ABI: dict[str, int | str] = {
    "version": "1",
    "magic_hex": "444345525401",
    "dcert_version": 1,
    "page_bytes": 65536,
    "max_dcert_bytes": 32768,
    "min_dcert_bytes": 50,
    "out_buf_min": 32768,
    "out_buf_max": 65496,
    "summary_bytes": 40,
    "summary_words_u32": 10,
    "max_arity": 256,
    "taint_set_and_constraints_bounded_by_payload": 1,
    "max_term_tags": 7,
    "max_decl_tags": 5,
    "sha256_checked_by_host": 1,
}

THEOREM_ANCHORS: tuple[str, ...] = (
    "Dao.Alignment.Runtime.DcertWasmParser.dcertParserWasmModule",
    "Dao.Alignment.Runtime.DcertWasmParser.dcertParserWasmBytes",
    "Dao.Alignment.Runtime.DcertWasmParser.dcertParserWasmModuleWf",
    "Dao.Alignment.Runtime.DcertWasmParser.dcertParserWasm_zero_imports",
    "Dao.Alignment.Runtime.DcertWasmParser.dcertParserWasm_zero_floats",
    "Dao.Alignment.Runtime.DcertWasmParser.dcertParserWasm_roundtrip",
    "Dao.Alignment.Runtime.DcertWasmParser.dcertParserWasm_refines_parseDcertSpec",
    "Dao.Alignment.Runtime.DcertWasmParser.dcertParserWasm_bounds_overflow_fails_closed",
    "Dao.Alignment.Runtime.DcertWasmParser.dcertParserWasm_truncated_fails_closed",
    "Dao.Alignment.Runtime.DcertWasmParser.dcertParserWasm_bad_magic_fails_closed",
    "Dao.Alignment.Runtime.DcertWasmParser.dcertParserWasm_reject_fails_closed",
)

_EMIT_LEAN_SOURCE = """import Dao.Alignment.Runtime.DcertWasmParser

private def listToByteArrayAux : List Nat → ByteArray → ByteArray
  | [], acc => acc
  | b :: rest, acc => listToByteArrayAux rest (acc.push b.toUInt8)

def main (args : List String) : IO Unit := do
  match args with
  | [outPath] =>
    let bytes := Dao.Alignment.Runtime.DcertWasmParser.dcertParserWasmBytes
    let ba := listToByteArrayAux bytes ByteArray.empty
    IO.FS.writeBinFile outPath ba
  | _ =>
    throw (IO.userError "usage: EmitVerifiedDcertParserWasm <out_path>")
"""

_NODE_VALIDATE_JS = r"""
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

const [hostPath, wasmPath] = process.argv.slice(2);
const { scanZeroFloatWasm } = await import(pathToFileURL(hostPath).href);
const wasmBytes = new Uint8Array(readFileSync(wasmPath));

if (!WebAssembly.validate(wasmBytes)) {
  throw new Error('daoli_verified_dcert_parser.wasm failed WebAssembly.validate');
}
scanZeroFloatWasm(wasmBytes, 'daoli_verified_dcert_parser.wasm');

const mod = new WebAssembly.Module(wasmBytes);
const imports = WebAssembly.Module.imports(mod);
if (imports.length !== 0) {
  throw new Error(`Expected 0 imports, got ${imports.length}`);
}

const rawExports = WebAssembly.Module.exports(mod).map((exp) => ({
  name: String(exp.name),
  kind: String(exp.kind),
}));
rawExports.sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0));

const inst = await WebAssembly.instantiate(mod, {});
const mem = inst.exports.memory;
if (!(mem instanceof WebAssembly.Memory)) {
  throw new Error('Missing exported WebAssembly.Memory "memory"');
}
const memBytes = mem.buffer.byteLength;
const memPages = Math.trunc(memBytes / 65536);

process.stdout.write(JSON.stringify({
  ok: true,
  webassembly_validate: true,
  zero_imports: true,
  zero_floats: true,
  memory_bytes: memBytes,
  memory_pages: memPages,
  exports: rawExports,
}));
"""


def _resolve_node_bin(node_bin: str | Path | None = None) -> str:
    if node_bin is not None:
        p = Path(node_bin)
        if p.is_file() and os.access(p, os.X_OK):
            return str(p)
        raise RuntimeError("node_binary_unavailable")
    env_bin = os.environ.get("DAOLI_NODE_BIN", "").strip()
    if env_bin:
        p = Path(env_bin)
        if p.is_file() and os.access(p, os.X_OK):
            return str(p)
        raise RuntimeError("node_binary_unavailable")
    pinned = Path("/opt/homebrew/Cellar/node/23.11.0/bin/node")
    if pinned.is_file() and os.access(pinned, os.X_OK):
        return str(pinned)
    found = shutil.which("node")
    if not found:
        raise RuntimeError("node_binary_unavailable")
    return found


def _find_lean_env(repo_root: Path) -> tuple[list[str], dict[str, str]]:
    lean_cmd = ["lean"]
    which_lean = shutil.which("lean")
    if which_lean:
        lean_cmd = [which_lean]
    else:
        elan_lean = Path.home() / ".elan" / "bin" / "lean"
        if elan_lean.is_file() and os.access(elan_lean, os.X_OK):
            lean_cmd = [str(elan_lean)]

    main_lib = repo_root / "formal" / ".lake" / "build" / "lib" / "lean"
    core_lib = repo_root / "formal" / "core-isolated" / ".lake" / "build" / "lib" / "lean"
    olean_rel = Path("Dao") / "Alignment" / "Runtime" / "DcertWasmParser.olean"
    paths: list[str] = []
    if (core_lib / olean_rel).is_file():
        paths.append(str(core_lib))
    if (main_lib / olean_rel).is_file() and str(main_lib) not in paths:
        paths.append(str(main_lib))
    if not paths:
        raise RuntimeError(
            "Compiled Dao.Alignment.Runtime.DcertWasmParser.olean not found; "
            "run `cd formal && ./lakew build Dao.Alignment.Runtime.DcertWasmParser`"
        )
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(paths)
    return lean_cmd, env


def emit_wasm_bytes_from_lean(repo_root: Path | None = None, timeout_s: int = 120) -> bytes:
    """Invoke `lean --run` to extract `dcertParserWasmBytes` from Lean 4."""
    root = (repo_root or REPO_ROOT).resolve()
    lean_cmd, lean_env = _find_lean_env(root)
    with tempfile.TemporaryDirectory(prefix="emit_verified_dcert_parser_") as tmp:
        tmp_dir = Path(tmp)
        lean_src = tmp_dir / "EmitVerifiedDcertParserWasm.lean"
        out_wasm = tmp_dir / "daoli_verified_dcert_parser.wasm"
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


def validate_verified_dcert_parser_wasm(
    wasm_bytes: bytes,
    *,
    repo_root: Path | None = None,
    node_bin: str | Path | None = None,
    timeout_s: int = 30,
) -> dict[str, Any]:
    """Validate `daoli_verified_dcert_parser.wasm` via Node validate + zero-float + ABI."""
    root = (repo_root or REPO_ROOT).resolve()
    host_mjs = root / HOST_MJS_REL
    if not host_mjs.is_file():
        raise RuntimeError(f"Missing WASM host helper: {HOST_MJS_REL.as_posix()}")
    resolved_node = _resolve_node_bin(node_bin)

    with tempfile.TemporaryDirectory(prefix="validate_verified_dcert_parser_") as tmp:
        tmp_dir = Path(tmp)
        wasm_file = tmp_dir / "daoli_verified_dcert_parser.wasm"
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
    for fn_name in EXPECTED_EXPORTS:
        if export_map.get(fn_name) != "function":
            raise RuntimeError(f"Missing required function export: {fn_name}")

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
        "module_name": "daoli_verified_dcert_parser",
        "lean_module": "Dao.Alignment.Runtime.DcertWasmParser",
        "lean_source_sha256": src_sha,
        "lean_export": "dcertParserWasmBytes",
        "dist_relpath": DEFAULT_WASM_REL.as_posix(),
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


def write_verified_dcert_parser_wasm_and_manifest(
    *,
    repo_root: Path | None = None,
    wasm_out: Path | None = None,
    manifest_out: Path | None = None,
    node_bin: str | Path | None = None,
) -> dict[str, Any]:
    """Emit WASM from Lean, validate, and write both WASM artifact and manifest JSON."""
    root = (repo_root or REPO_ROOT).resolve()
    target_wasm = (wasm_out or (root / DEFAULT_WASM_REL)).resolve()
    target_manifest = (manifest_out or (root / DEFAULT_MANIFEST_REL)).resolve()

    wasm_bytes = emit_wasm_bytes_from_lean(root)
    validation = validate_verified_dcert_parser_wasm(
        wasm_bytes,
        repo_root=root,
        node_bin=node_bin,
    )
    manifest = build_manifest_dict(wasm_bytes, validation, repo_root=root)

    target_wasm.parent.mkdir(parents=True, exist_ok=True)
    target_wasm.write_bytes(wasm_bytes)
    target_manifest.parent.mkdir(parents=True, exist_ok=True)
    target_manifest.write_text(
        json.dumps(manifest, indent=2, ensure_ascii=False, sort_keys=False) + "\n",
        encoding="utf-8",
    )
    return manifest


def check_verified_dcert_parser_wasm_manifest(
    *,
    repo_root: Path | None = None,
    wasm_path: Path | None = None,
    manifest_path: Path | None = None,
    node_bin: str | Path | None = None,
    check_lean_repro: bool = True,
) -> dict[str, Any]:
    """Check manifest against live Lean emission and (if present) on-disk WASM artifact."""
    root = (repo_root or REPO_ROOT).resolve()
    target_wasm = (wasm_path or (root / DEFAULT_WASM_REL)).resolve()
    target_manifest = (manifest_path or (root / DEFAULT_MANIFEST_REL)).resolve()

    if not target_manifest.is_file():
        raise RuntimeError(f"Missing manifest: {DEFAULT_MANIFEST_REL.as_posix()}")
    manifest = json.loads(target_manifest.read_text(encoding="utf-8"))

    disk_checked = False
    if target_wasm.is_file():
        disk_bytes = target_wasm.read_bytes()
        disk_val = validate_verified_dcert_parser_wasm(
            disk_bytes,
            repo_root=root,
            node_bin=node_bin,
        )
        disk_manifest = build_manifest_dict(disk_bytes, disk_val, repo_root=root)
        if disk_manifest != manifest:
            raise RuntimeError(
                f"On-disk WASM does not match manifest: "
                f"disk_sha256={disk_manifest['sha256']} "
                f"manifest_sha256={manifest.get('sha256')}"
            )
        disk_checked = True

    lean_checked = False
    if check_lean_repro:
        lean_bytes = emit_wasm_bytes_from_lean(root)
        lean_val = validate_verified_dcert_parser_wasm(
            lean_bytes,
            repo_root=root,
            node_bin=node_bin,
        )
        lean_manifest = build_manifest_dict(lean_bytes, lean_val, repo_root=root)
        if lean_manifest != manifest:
            raise RuntimeError(
                f"Lean-emitted WASM does not match manifest: "
                f"lean_sha256={lean_manifest['sha256']} "
                f"manifest_sha256={manifest.get('sha256')}"
            )
        lean_checked = True

    if not disk_checked and not lean_checked:
        src_sha = _compute_lean_source_sha256(root)
        if manifest.get("lean_source_sha256") != src_sha:
            raise RuntimeError(
                f"lean_source_sha256 mismatch: actual={src_sha} "
                f"manifest={manifest.get('lean_source_sha256')}"
            )

    return {
        "ok": True,
        "sha256": str(manifest["sha256"]),
        "bytes": int(manifest["bytes"]),
        "disk_wasm_checked": disk_checked,
        "lean_repro_checked": lean_checked,
        "exports_count": len(manifest.get("exports") or []),
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="emit-verified-dcert-parser-wasm",
        description="Emit and validate Lean-compiled daoli_verified_dcert_parser.wasm.",
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="Emit WASM and write manifest JSON.")
    mode.add_argument(
        "--check",
        action="store_true",
        help="Verify manifest + Lean reproducibility (+ disk WASM if present).",
    )
    parser.add_argument("--out", default=None, help="Emit and validate WASM to a custom path.")
    parser.add_argument("--no-lean-repro", action="store_true", help="Check only disk WASM.")
    parser.add_argument("--json", action="store_true", dest="as_json", help="Print JSON result.")
    args = parser.parse_args(argv)

    try:
        if args.out is not None:
            out_path = Path(args.out).resolve()
            wasm_bytes = emit_wasm_bytes_from_lean(REPO_ROOT)
            validation = validate_verified_dcert_parser_wasm(wasm_bytes, repo_root=REPO_ROOT)
            manifest = build_manifest_dict(wasm_bytes, validation, repo_root=root)
            out_path.parent.mkdir(parents=True, exist_ok=True)
            out_path.write_bytes(wasm_bytes)
            result: dict[str, Any] = {
                "ok": True,
                "mode": "out",
                "bytes": manifest["bytes"],
                "sha256": manifest["sha256"],
                "exports_count": len(manifest["exports"]),
            }
        elif args.write:
            manifest = write_verified_dcert_parser_wasm_and_manifest(repo_root=REPO_ROOT)
            result = {
                "ok": True,
                "mode": "write",
                "dist_relpath": manifest["dist_relpath"],
                "bytes": manifest["bytes"],
                "sha256": manifest["sha256"],
                "exports_count": len(manifest["exports"]),
            }
        else:
            info = check_verified_dcert_parser_wasm_manifest(
                repo_root=REPO_ROOT,
                check_lean_repro=not bool(args.no_lean_repro),
            )
            result = {"mode": "check", **info}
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
            f"VERIFIED_DCERT_PARSER_WASM_OK ({result['mode']}): "
            f"bytes={result['bytes']} sha256={result['sha256'][:16]}... "
            f"exports={result['exports_count']} (0 imports, 0 floats, 1 page = 64 KiB)"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
