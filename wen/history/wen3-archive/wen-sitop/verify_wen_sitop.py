#!/usr/bin/env python3
"""Self-contained verification harness for `daoli-wasm/wen-sitop/` (`Ops 0..7`).

Properties enforced:
- Strictly zero Lean processes (`EXACT_LEAN=0`).
- Zero bare Python `assert` statements (`python3 -B -O` safe).
- Zero hardcoded user home paths (discovers `wen-stage2.wasm` via `git rev-parse --git-common-dir` fallback).
- Bootstrap fixed-point parity check: `wen-stage2.wasm == stage3` (bit-exact SHA-256).
- Runs `daoli-wasm/tests/test_wen_sitop_wasm.mjs` on `node --no-maglev`.
"""

from __future__ import annotations

import hashlib
import json
import os
import pathlib
import shutil
import subprocess
import sys


HERE = pathlib.Path(__file__).resolve().parent
DAOLI_WASM = HERE.parents[2]  # wen/ (this file lives in wen/history/wen3-archive/wen-sitop/)
REPO_ROOT = DAOLI_WASM.parent
COMPILER_BUNDLE = HERE.parent / "wen-compiler" / "bundle.mjs"
NODE_TEST = DAOLI_WASM / "tests" / "test_wen_sitop_wasm.mjs"


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def find_node() -> str:
    pinned = "/opt/homebrew/Cellar/node/23.11.0/bin/node"
    if os.path.exists(pinned):
        return pinned
    found = shutil.which("node")
    if not found:
        raise FileNotFoundError("node executable not found")
    return found


def resolve_common_root() -> pathlib.Path:
    cp = subprocess.run(
        ["git", "rev-parse", "--git-common-dir"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    gc = pathlib.Path(cp.stdout.strip())
    if not gc.is_absolute():
        gc = (REPO_ROOT / gc).resolve()
    return gc.parent


def find_stage2() -> pathlib.Path:
    common = resolve_common_root()
    candidates = [
        DAOLI_WASM / "web" / "dist" / "wen-stage2.wasm",
        DAOLI_WASM / "target" / "phase4b" / "wen-stage2.wasm",
    ]
    for base in (REPO_ROOT, common):
        for root_dir in ("wen", "daoli-wasm"):
            candidates.append(base / root_dir / "web" / "dist" / "wen-stage2.wasm")
            candidates.append(base / root_dir / "target" / "phase4b" / "wen-stage2.wasm")
    for p in candidates:
        if p.is_file():
            return p
    raise FileNotFoundError("wen-stage2.wasm not found under wen/ or daoli-wasm/")


def check_stage2_fixed_point(node_bin: str, stage2_path: pathlib.Path) -> dict:
    js = r"""
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

const [stage2Path, bundlePath] = process.argv.slice(1);
const s2 = readFileSync(stage2Path);
const s2Mod = new WebAssembly.Module(s2);
const inst = new WebAssembly.Instance(s2Mod, {}).exports;
inst.daoli_reset();
const { bundle } = await import(pathToFileURL(bundlePath).href);
const src = Buffer.from(bundle(), 'utf8');
const ptr = inst.daoli_alloc(src.length) >>> 0;
new Uint8Array(inst.memory.buffer, ptr, src.length).set(src);
const res = BigInt.asUintN(64, inst.daoli_invoke(1, ptr, src.length));
const s3 = Buffer.from(new Uint8Array(inst.memory.buffer, Number(res >> 32n), Number(res & 0xffffffffn)));
const sha = (b) => createHash('sha256').update(b).digest('hex');
console.log(JSON.stringify({ stage2_bytes: s2.length, stage3_bytes: s3.length, stage2_sha256: sha(s2), stage3_sha256: sha(s3) }));
"""
    cp = subprocess.run(
        [node_bin, "--no-maglev", "--input-type=module", "-e", js, str(stage2_path), str(COMPILER_BUNDLE)],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    info = json.loads(cp.stdout.strip())
    check(info["stage2_sha256"] == info["stage3_sha256"], f"Stage2 != Stage3: {info}")
    return info


def main() -> int:
    node_bin = find_node()
    stage2_path = find_stage2()
    fp = check_stage2_fixed_point(node_bin, stage2_path)
    env = dict(os.environ)
    env["EXACT_LEAN"] = "0"
    cp = subprocess.run(
        [node_bin, "--no-maglev", str(NODE_TEST)],
        cwd=REPO_ROOT,
        env=env,
        capture_output=True,
        text=True,
    )
    if cp.returncode != 0:
        sys.stderr.write(cp.stdout)
        sys.stderr.write(cp.stderr)
        return cp.returncode
    sitop_info = json.loads(cp.stdout.strip())
    check(sitop_info.get("ok") is True, f"test_wen_sitop_wasm failed: {sitop_info}")
    print(json.dumps({"ok": True, "bootstrap": fp, "wen_sitop": sitop_info}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
